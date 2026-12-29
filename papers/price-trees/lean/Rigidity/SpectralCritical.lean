import Rigidity.SpectralMass

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}

private theorem spectral_price_count {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {k : ℕ} (hk : 2 ≤ k) {p : Slot k → ℝ} (hp : ∀ i, 0 < p i) :
    (k:ℝ)-1 ≤ R^s * (∑ i, (p i)^(-s)) + (∑ i, p i) / R := by
  have h (i : Slot k) : 1 ≤ R^s * (p i)^(-s) + p i / R := by
    rcases le_total (p i) R with g|g
    · apply le_add_of_le_of_nonneg _ (div_nonneg (hp i).le hR.le)
      rw [rpow_neg (hp i).le,←div_eq_mul_inv]
      exact (one_le_div (rpow_pos_of_pos (hp i) _)).mpr (rpow_le_rpow (hp i).le g hs.le)
    exact le_add_of_nonneg_of_le (mul_nonneg (rpow_nonneg hR.le _)
      (rpow_nonneg (hp i).le _)) ((one_le_div hR).mpr g)
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_add_distrib,
    ←mul_sum,div_eq_mul_inv,←sum_mul] at e
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at e
  rw [div_eq_mul_inv]
  exact e

private theorem spectral_choose_size {B C α s : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hs : s*(α-1) < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ (4*C*(k:ℝ)^(α-1))^s * B < (k:ℝ)/4 := by
  let y := 4 * (4*C)^s * B
  let a := (α-1)*s
  have ha : 0 < 1-a := by unfold a;linarith
  have hy : 0 < y := by unfold y;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (y^((1-a)⁻¹)))
  obtain ⟨hk,he⟩ := max_lt_iff.mp hk
  have ht : 0 < (k:ℝ) := by linarith
  have h : y < (k:ℝ)^(1-a) := by
    have g := rpow_lt_rpow (by positivity) he ha
    rwa [←rpow_mul hy.le,inv_mul_cancel₀ ha.ne',rpow_one] at g
  rw [rpow_sub ht,rpow_one,lt_div_iff₀ (rpow_pos_of_pos ht _)] at h
  refine ⟨k,by exact_mod_cast hk.le,?_⟩
  rw [mul_rpow (by positivity) (by positivity),←rpow_mul ht.le]
  change (4*C)^s * (k:ℝ)^a * B < _
  unfold y at h
  linarith

private theorem spectral_cost_fail {B C α s : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hs : 0 < s) (he : s*(α-1) < 1)
    (h : ∀ k : ℕ, 2 ≤ k → ∃ p : Slot k → ℝ, (∀ i, 0 < p i) ∧
      (∑ i, p i) ≤ C*(k:ℝ)^α ∧ ∑ i, (p i)^(-s) ≤ B) : False := by
  obtain ⟨k,hk,hu⟩ := spectral_choose_size hb hc he
  obtain ⟨p,hp,h₁,h₂⟩ := h k hk
  let R := 4*C*(k:ℝ)^(α-1)
  have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : (0:ℝ) < k := by linarith
  have hR : 0 < R := by unfold R;positivity
  have hv : (∑ i, p i) / R ≤ (k:ℝ)/4 := by
    rw [div_le_iff₀ hR]
    apply h₁.trans_eq
    unfold R
    rw [rpow_sub ht',rpow_one]
    field_simp
  have hl := spectral_price_count hs hR hk hp
  have hw := (mul_le_mul_of_nonneg_left h₂ (rpow_nonneg hR.le s)).trans_lt hu
  linarith


variable [CompactSpace X] [Nonempty X]

/-- No limiting mass flow or uniform leaf balance is needed here.
A linear bound on the total cost at the correct power is sufficient. -/
theorem spectral_no_strict {z C : ℝ} (hr : ∀ i x, 5/2 ≤ r i x)
    (hu : ∀ i x, r i x ≤ 5) (hz : 0 < z) (hz' : z < 1) (hc : 0 < C)
    (h : ∀ k : ℕ, 2 ≤ k → ∃ (L : SplitRows k) (W : Slot k → List Bool) (x : X), SpectralLabels L W ∧
      ∑ i, spectralPrice T r x (W i) ≤ C * (k:ℝ)^(1/z)) :
    ∀ n, ∃ x, 1 ≤ spectralPower T r (z/(1-z)) n x := by
  let d := z/(1-z)
  have hd : 0 < d := div_pos hz (sub_pos.mpr hz')
  have hdual : 1 ≤ spectralDual T r d := by
    by_contra! hm
    obtain ⟨s,hs,h₁,h₂⟩ := spectral_shift_down hr hu hd hm
    obtain ⟨B,hb,hB⟩ := spectral_internal_uniform hr h₂
    have he : s * (1/z - 1) < 1 := by
      have hy := (lt_div_iff₀ (sub_pos.mpr hz')).mp h₁
      rw [show 1/z - 1 = (1-z)/z by field_simp,←mul_div_assoc,div_lt_one hz]
      exact hy
    refine spectral_cost_fail hb hc hs he fun k hk => ?_
    obtain ⟨L,W,x,hw,ht⟩ := h k hk
    exact ⟨fun i => spectralPrice T r x (W i),fun _ => spectralPrice_pos T hr _ _,ht,hB hw x⟩
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨Classical.arbitrary X,le_rfl⟩
  obtain ⟨x,hx⟩ := (spectral_max T hr d n).1
  refine ⟨x,?_⟩
  have hg := hdual.trans (spectral_dual_le_root T hr _ (Nat.pos_of_ne_zero hn))
  rw [hx] at hg
  exact le_of_not_gt fun he =>
    (rpow_lt_one (spectral_power_pos T hr d n x).le he (by positivity)).not_ge hg

end
end Rigidity
