import Rigidity.RestrictSchedule

/-! Average repeated projected stages with duration weights. For a test
on the shorter chain its pullback is constant on each merged block. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}

open RestrictSchedule
variable {f : Fin k → Fin n} {F : EntropyFlag n r} (S : RestrictSchedule f F m)
  {x : ℝ}

def RestrictSchedule.coeff (i : Fin (m+1)) (j : Fin (r+1)) := S.piece i j / S.length i
def RestrictSchedule.law (i : Fin (m+1)) := mixLaw (S.coeff i) (restrictLaw f F)

theorem RestrictSchedule.coeff_nonneg (i j) : 0 ≤ S.coeff i j :=
  div_nonneg (S.piece_nonneg i j) (S.length_pos i).le

theorem RestrictSchedule.coeff_total (i) : ∑ j, S.coeff i j = 1 := by
  simp only [coeff,div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ (S.length_pos i).ne'

theorem RestrictSchedule.law_total (i) : ∑ y, S.law i y = 1 := by
  unfold law mixLaw
  rw [sum_comm]
  simp only [←mul_sum,restrictLaw_total,mul_one,S.coeff_total]

theorem RestrictSchedule.law_supported (i y) (hy : liftBits y ∉ S.A i) : S.law i y = 0 := by
  unfold law mixLaw
  refine sum_eq_zero fun j _ => ?_
  by_cases h : restrictSpace f F j = S.A i
  · rw [restrictLaw_supported f F j y (by rw [h]; exact hy),mul_zero]
  simp [coeff,piece,h]

theorem RestrictSchedule.law_budget (i : Fin (m+1)) (W : RowSpace k) :
    (∑ j, S.piece i j * (pressEntropy (restrictLaw f F j) W - pressRank (S.A i) W)) ≤
      S.length i * (pressEntropy (S.law i) W - pressRank (S.A i) W) := by
  have h := partitionEntropy_mix (S.coeff i) (S.coeff_nonneg i) (S.coeff_total i)
      (restrictLaw f F) (restrictLaw_nonneg f F) (restrictLaw_total f F) _ (coset_equiv W)
  rw [mul_sub]
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
  refine sub_le_sub ?_ le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (S.length_pos i).le)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [coeff,←mul_assoc,mul_div_cancel₀ _ (S.length_pos i).ne']
  exact le_rfl

def RestrictSchedule.pull (W : Fin (m+1) → RowSpace k) (j : Fin (r+1)) :=
  diagonalLine k ⊔ ⨆ i, ⨆ _ : S.A i ≤ restrictSpace f F j, W i

theorem RestrictSchedule.pull_mono (W : Fin (m+1) → RowSpace k) : Monotone (S.pull W) := by
  intro i j hij
  apply sup_le_sup le_rfl
  refine iSup₂_le fun l hl => ?_
  exact le_iSup₂_of_le l (hl.trans (restrictSpace_mono f F hij)) le_rfl

theorem RestrictSchedule.pull_sub {W} (hw : ∀ i, W i ≤ S.A i) (j) :
    diagonalLine k ≤ S.pull W j ∧ S.pull W j ≤ restrictSpace f F j :=
  ⟨le_sup_left,sup_le (restrictSpace_diagonal _ _ _) (iSup₂_le fun i hi => (hw i).trans hi)⟩

theorem RestrictSchedule.pull_eq {W : Fin (m+1) → RowSpace k} (hm : Monotone W)
    (hd : ∀ i, diagonalLine k ≤ W i) {i j} (h : restrictSpace f F j = S.A i) :
    S.pull W j = W i :=
  le_antisymm (sup_le (hd i) (iSup₂_le fun _ hl => hm
    (S.grows.le_iff_le.mp (hl.trans_eq h)))) (le_sup_of_le_right (le_iSup₂_of_le i h.ge le_rfl))

theorem RestrictSchedule.diagonal_null {j : Fin (r+1)} (he : restrictSpace f F j = diagonalLine k) :
    pressEntropy (restrictLaw f F j) (diagonalLine k) = 0 := by
  unfold pressEntropy partitionEntropy
  rw [neg_eq_zero]
  refine sum_eq_zero fun u _ => ?_
  by_cases hu : liftBits u ∈ diagonalLine k
  · have eq : blockMass (restrictLaw f F j) (fun x y => liftBits x - liftBits y ∈ diagonalLine k) u =
        1 := by
      refine (sum_congr rfl fun v _ => ?_).trans (restrictLaw_total f F j)
      by_cases hv : liftBits v ∈ diagonalLine k
      · simp [Submodule.sub_mem _ hu hv]
      simp [restrictLaw_supported f F j v (by rw [he]; exact hv)]
    rw [eq,log_one,mul_zero]
  rw [restrictLaw_supported f F j u (by rw [he]; exact hu),zero_mul]

theorem RestrictSchedule.pull_budget {W : Fin (m+1) → RowSpace k} (hm : Monotone W)
    (hd : ∀ i, diagonalLine k ≤ W i) (hw : ∀ i, W i ≤ S.A i)
    (j : Fin (r+1)) :
    stageLength F 0 j *
        (pressEntropy (restrictLaw f F j) (S.pull W j) - pressRank (restrictSpace f F j) (S.pull W j)) =
      ∑ i, S.piece i j * (pressEntropy (restrictLaw f F j) (W i) - pressRank (S.A i) (W i)) := by
  rcases (restrictSpace_diagonal f F j).eq_or_lt with e|e
  · have eq := le_antisymm ((S.pull_sub hw j).2.trans_eq e.symm) (S.pull_sub hw j).1
    rw [eq,diagonal_null e.symm,←e,pressRank,sub_self,sub_zero,mul_zero]
    symm
    refine sum_eq_zero fun i _ => ?_
    simp only [piece,←e,ite_eq_right (S.strict i).ne,zero_mul]
  obtain ⟨i,hi⟩ := S.covers _ e
  rw [S.pull_eq hm hd hi.symm,sum_eq_single_of_mem i (mem_univ _)]
  · simp [piece,hi]
  intro l _ hl
  have hn : restrictSpace f F j ≠ S.A l := fun h => hl (S.grows.injective (hi.trans h)).symm
  simp [piece,hn]

theorem RestrictSchedule.weak {G : EntropyFlag k m} (hf : weakEntropy F) (hx : 0 < x)
    (hV : G.V = S.A) (hl : G.law = S.law) (ht : ∀ i, G.time i = S.clock i / x) :
    weakEntropy G := by
  intro W hW
  have hw : ∀ i, W i ≤ S.A i := fun i => (hV ▸ (hW.2 i).2)
  have h := restrict_tests f F hf _ (S.pull_mono W) (S.pull_sub hw)
  simp_rw [S.pull_budget hW.1 (fun i => (hW.2 i).1) hw] at h
  rw [sum_comm] at h
  have h' := h.trans (sum_le_sum (fun i _ => S.law_budget i (W i)))
  refine (div_nonneg h' hx.le).trans_eq ?_
  unfold entropySurplus
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hr : rankCost G W i = pressRank (S.A i) (W i) := by
    unfold rankCost
    rw [hV]
    exact Nat.cast_sub (Submodule.finrank_mono (hw i))
  rw [hr,S.clock_length ht,cosetEntropy,hl,pressEntropy]
  ring

end
end Rigidity
