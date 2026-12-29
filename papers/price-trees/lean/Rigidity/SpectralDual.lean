import Rigidity.SpectralEstimates

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}

variable [CompactSpace X] [Nonempty X]

theorem spectral_approx (hr : ∀ i x, 5/2 ≤ r i x) (h : spectralDual T r s < b) :
    ∃ y : ℝ, y < b ∧ ∃ f : C(X,ℝ), (∀ x, 0 < f x) ∧
      ∀ x, spectralStep T r s f x ≤ y * f x := by
  by_contra hn
  exact h.not_ge (spectral_lower hr fun y f hf hy =>
    le_of_not_gt fun e => hn ⟨y,e,f,hf,hy⟩)

theorem spectral_limit (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ) :
    Tendsto (fun n : ℕ => (spectralMax T r s n)^((n:ℝ)⁻¹)) atTop
      (𝓝 (spectralDual T r s)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn =>
      hy.trans_le (spectral_dual_le_root T hr s hn)
  obtain ⟨b,hb,f,hf,h⟩ := spectral_approx hr hy
  obtain ⟨C,hC,hp⟩ := spectral_iterate hr hf h
  have hpos := spectral_rate_pos hr hf h
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hpos).mpr hb)
  filter_upwards [ht.eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with n hn hn'
  have he : C * b^n < y^n := by
    rw [←lt_div_iff₀ (pow_pos hpos n),←div_pow]
    exact hn
  obtain ⟨x,hx⟩ := (spectral_max T hr s n).1
  rw [hx]
  have hu := (hp n x).trans_lt he
  exact (rpow_lt_rpow (spectral_power_pos T hr s n x).le hu
    (by positivity : 0 < (n:ℝ)⁻¹)).trans_eq
    (pow_rpow_inv_natCast (hpos.trans hb).le hn'.ne')

theorem spectral_shift {t : ℝ} (hr : ∀ i x, 5/2 ≤ r i x) (hs : s ≤ t) :
    spectralDual T r t ≤ (5/2)^(s-t) * spectralDual T r s := by
  let q : ℝ := (5/2)^(s-t)
  have hq : 0 < q := by unfold q; positivity
  rw [mul_comm,←div_le_iff₀ hq]
  refine spectral_lower hr fun y f hf hy => ?_
  rw [div_le_iff₀ hq,mul_comm]
  refine spectral_upper hr hf fun x => ?_
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hy x) hq.le)
  unfold spectralStep
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf _).le
  have he : (r i x)^(s-t) ≤ q :=
    rpow_le_rpow_of_nonpos (by norm_num) (hr i x) (sub_nonpos.mpr hs)
  have hpos : 0 < r i x := by linarith [hr i x]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (rpow_nonneg hpos.le _))
  rw [←rpow_add hpos,show s - t + -s = -t by ring]

theorem spectral_poly {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ C*((n:ℝ)+1) ≤ (1+ε)^n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3*C / ε^2)
  have hm0 : 0 < (m:ℝ) := (by positivity : 0 < 3*C / ε^2).trans hm
  have hm' : 0 < m := by exact_mod_cast hm0
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm'
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨m*2,by omega,?_⟩
  push_cast
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)*ε)
    (show (m:ℝ)*ε ≤ (1+ε)^m from (le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_le_pow (by linarith) m)) 2)
  linarith [mul_le_mul_of_nonneg_left h1 hc.le,mul_lt_mul_of_pos_left hm hm0]


theorem SpectralBounds.critical (hr : ∀ i x, 5/2 ≤ r i x) (h : SpectralBounds T r d) :
    spectralDual T r d = 1 := by
  obtain ⟨c,C,hc,hC,lo,hi⟩ := h
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,hn,hu⟩ := spectral_poly hC he
    obtain ⟨f,hf,h⟩ := spectral_trial hr (by positivity : 0 < 1+ε) hn
      (fun x => (hi n x).trans hu)
    exact spectral_upper hr hf h
  refine spectral_lower hr fun b f hf h => ?_
  by_contra! hb
  obtain ⟨y,hy,g⟩ := spectral_iterate hr hf h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (spectral_rate_pos hr hf h).le hb
  have he : Tendsto (fun n : ℕ => y*b^n) atTop (𝓝 0) := by simpa using ht.const_mul y
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hc)).exists
  obtain ⟨x,hx⟩ := lo n
  exact hn.not_ge (hx.trans (g n x))

theorem SpectralBounds.test (hr : ∀ i x, 5/2 ≤ r i x) (h : SpectralBounds T r d) :
    spectralTest T r d := by
  have h₁ := h.critical hr
  constructor
  · intro f hf
    obtain ⟨⟨x,hx⟩,hu⟩ := spectral_price T hr d hf
    have ht := spectral_upper hr hf hu
    rw [h₁,hx,le_div_iff₀ (hf x),one_mul] at ht
    exact ⟨x,ht⟩
  intro ε hε
  obtain ⟨b,hb,f,hf,hf'⟩ := spectral_approx hr
    (show spectralDual T r d < 1+ε by rw [h₁]; linarith)
  exact ⟨f,hf,fun x => (hf' x).trans (mul_le_mul_of_nonneg_right hb.le (hf x).le)⟩


theorem SpectralBounds.unique (hr : ∀ i x, 5/2 ≤ r i x) (h : SpectralBounds T r d)
    (s : ℝ) : spectralDual T r s = 1 ↔ s = d := by
  have hd := h.critical hr
  refine ⟨fun e => ?_,fun he => he.symm ▸ hd⟩
  rcases lt_trichotomy s d with hl|he|hl
  · have h₁ := spectral_shift (T:=T) hr hl.le
    rw [hd,e,mul_one] at h₁
    exact ((rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hl)).not_ge h₁).elim
  · exact he
  have h₁ := spectral_shift (T:=T) hr hl.le
  rw [hd,e,mul_one] at h₁
  exact ((rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hl)).not_ge h₁).elim

theorem SpectralBounds.formula (hr : ∀ i x, 5/2 ≤ r i x) (h : SpectralBounds T r d)
    (s : ℝ) : Tendsto (fun n : ℕ => (spectralMax T r s n)^((n:ℝ)⁻¹)) atTop (𝓝 1) ↔ s = d := by
  rw [←h.unique hr s]
  exact ⟨fun e => tendsto_nhds_unique (spectral_limit T hr s) e,
    fun he => he ▸ spectral_limit T hr s⟩

end
end Rigidity
