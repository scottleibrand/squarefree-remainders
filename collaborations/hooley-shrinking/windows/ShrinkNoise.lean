import ShrinkSharp

/-! Use one positive final smoothing kernel. Only its oscillation over
a unit distance enters the comparison. Intermediate bands may have signs. -/
noncomputable section
open Filter Topology DeltaLimit CenterWindow Real MeasureTheory
namespace Shrink

def raw (n : ℕ) : Cloud := ⟨n.divisors, fun i => log i, 1, zero_le_one⟩

theorem raw_peak (n : ℕ) (w : ℝ) : (raw n).peak w = delta n w := by
  simp [Cloud.peak,Cloud.count,raw,delta,Finset.sum_boole]

lemma local_average {c : Cloud} {K : ℝ → ℝ} (hk : Cloud.Noise K) {e : ℝ}
    (osc : ∀ a b, |a-b| ≤ 1 → c.smooth K a - c.smooth K b ≤ e) (a : ℝ) :
    c.smooth K a ≤ c.peak 1 + e := by
  have h : (∫ _ : ℝ in Set.Ioc a (a+1), (c.smooth K a - e)) ≤ c.peak 1 := by
    refine le_trans (setIntegral_mono_on (integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (c.smooth_int hk).integrableOn measurableSet_Ioc ?_) (c.lower hk a 1)
    intro b hb
    have h := osc a b (abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩)
    linarith
  rw [Cloud.len _ _ _ zero_le_one,one_mul] at h
  linarith

theorem noise_upper {K : ℝ → ℝ} (hk : Cloud.Noise K) {w d e : ℝ} (hw : 0 < w)
    (hd : 0 < d) (hd1 : d < 1)
    (hp : 1-d ≤ ∫ z in Set.Icc (-(d*w)) (d*w), K z)
    (n : ℕ) (osc : ∀ a b, |a-b| ≤ 1 → (raw n).smooth K a - (raw n).smooth K b ≤ e) :
    delta n w / w ≤ ((1+2*d)/(1-d))*(delta n 1+e) := by
  have h1 := sub_pos.mpr hd1
  rw [← raw_peak,← raw_peak,div_le_iff₀ hw]
  apply ciSup_le
  intro a
  have h := (mul_le_mul_of_nonneg_right hp ((raw n).count_nn w a)).trans
    (((raw n).upper hk a w (d*w)).trans (setIntegral_mono_on
      ((raw n).smooth_int hk).integrableOn (integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
      (fun y _ => local_average hk osc y)))
  rw [Cloud.len _ _ _ (by positivity)] at h
  calc
    _ ≤ (w+2*(d*w))*((raw n).peak 1+e) / (1-d) := (le_div_iff₀' h1).mpr h
    _ = _ := by field_simp

def gain (d : ℝ) := (1+2*d)/(1-d)

theorem via_noise {c : ℝ} (hc : HasConstant c) (pc : 0 < c)
    {w : ℝ → ℝ} (pw : ∀ᶠ x in atTop, 0 < w x) (tw : Tendsto w atTop (𝓝 0))
    (K : ℝ → ℝ → ℝ) (hk : ∀ᶠ x in atTop, Cloud.Noise (K x))
    (tails : ∀ d : ℝ, 0 < d → ∀ᶠ x in atTop,
       1-d ≤ ∫ z in Set.Icc (-(d*w x)) (d*w x), K x z)
    (e : ℝ → ℕ → ℝ) (cost : Tendsto (fun x => size x (e x)) atTop (𝓝 0))
    (osc : ∀ᶠ x in atTop, ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ∀ a b, |a-b| ≤ 1 →
      (raw n).smooth (K x) a - (raw n).smooth (K x) b ≤ e x n) :
    Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨floor_limit hc pw tw,?_⟩
  intro b hb
  have base : Tendsto (fun x => ratio x 1) atTop (𝓝 c) := by
    simpa [ratio,mass] using hc 1 one_pos
  have id0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have gain0 : Tendsto gain (𝓝[>] 0) (𝓝 1) := by
    simpa [gain] using! ((id0.const_mul 2).const_add 1).div (id0.const_sub 1) (by norm_num)
  have slack := (gain0.mul_const (√c)).eventually_lt_const
    (show 1*√c < √b by rw [one_mul]; exact sqrt_lt_sqrt pc.le hb)
  obtain ⟨d,hd,h1,hs⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((id0.eventually_lt_const one_pos).and slack)).exists
  have near := (base.sqrt.add cost).const_mul (gain d)
  rw [add_zero] at near
  filter_upwards [near.eventually_lt_const hs,pw,hk,tails d hd,osc] with x f p h a o
  have hg : 0 ≤ gain d := div_nonneg (by positivity) (sub_pos.mpr h1).le
  have est : √(ratio x (w x)) ≤ gain d*(√(ratio x 1) + size x (e x)) := by
    rw [← size_ratio x p,← size_ratio x one_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (triangle x (fun n => delta n 1 / 1) (e x)) hg)
    rw [← scale_size x hg]
    apply size_le
    intro n hn
    rw [div_one]
    exact ⟨div_nonneg (delta_nn _ _) p.le,noise_upper h p hd h1 a n (o n hn)⟩
  exact lt_of_not_ge fun hh => (not_lt_of_ge (sqrt_le_sqrt hh)) (est.trans_lt f)

#print axioms noise_upper
#print axioms via_noise
end Shrink
