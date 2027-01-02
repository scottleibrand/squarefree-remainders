import ShrinkNorm
noncomputable section
open Finset Filter Real Topology CenterWindow DeltaLimit
namespace Shrink

def Contrast (x w A ε : ℝ) : Prop :=
  ∃ (f g : ℝ → ℝ) (S : Finset ℕ) (e : ℕ → ℕ → ℝ),
    (∀ y, pulse w y / w ≤ f y) ∧ (∀ y, g y ≤ A*pulse 1 y) ∧
    (∀ n ∈ Icc 1 ⌊x⌋₊, ∀ a, test n a (fun y => f y - g y) ≤ ∑ i ∈ S, e i n) ∧
    ∑ i ∈ S, size x (e i) ≤ ε

theorem root_bound {x w A ε : ℝ} (hw : 0 < w) (ha : 0 ≤ A) (h : Contrast x w A ε) :
    √(ratio x w) ≤ A * √(ratio x 1) + ε := by
  obtain ⟨f,g,S,e,up,lo,err,small⟩ := h
  rw [← size_ratio x hw,← size_ratio x one_pos,← scale_size x ha]
  refine le_trans ?_ ((triangle x _ (fun n => ∑ i ∈ S, e i n)).trans
    (add_le_add le_rfl ((join x S e).trans small)))
  apply size_le
  intro n hn
  rw [div_one]
  exact ⟨div_nonneg (delta_nn _ _) hw.le,signed ha hw up lo n (err n hn)⟩

theorem asymptotic {c : ℝ} (hc : HasConstant c) (pc : 0 < c)
    {w : ℝ → ℝ} (pw : ∀ᶠ x in atTop, 0 < w x) (tw : Tendsto w atTop (𝓝 0))
    (bands : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, Contrast x (w x) (1+ε) ε) :
    Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨floor_limit hc pw tw,?_⟩
  intro b hb
  have base : Tendsto (fun x => ratio x 1) atTop (𝓝 c) := by
    simpa [ratio,mass] using hc 1 one_pos
  have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have slack : Tendsto (fun e : ℝ => (1+e)*√c + e) (𝓝[>] 0) (𝓝 √c) := by
    simpa using! (((id0.const_add 1).mul_const (√c)).add id0)
  obtain ⟨ε,hε,hs⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (slack.eventually_lt_const (sqrt_lt_sqrt pc.le hb))).exists
  have near := ((base.sqrt.const_mul (1+ε)).add_const ε).eventually_lt_const hs
  filter_upwards [near,bands ε hε,pw] with x hn he hp
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge (sqrt_le_sqrt h)) ((root_bound hp (by positivity) he).trans_lt hn)

/-- The remaining estimate only concerns a signed pair of kernels,
with arbitrary choice of dyadic decomposition. -/
theorem sharp :
    ∃ c : ℝ, 3 / (Real.pi ^ 2 * (3/2 - Real.log 2)) ≤ c ∧ HasConstant c ∧
      ∀ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) → Tendsto w atTop (𝓝 0) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, Contrast x (w x) (1+ε) ε) →
        Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  obtain ⟨c,lb,p,h⟩ := Hooley.second_moment
  exact ⟨c,lb,h,fun _ => asymptotic h p⟩

#print axioms root_bound
#print axioms sharp
end Shrink
