import SlopeRate
import SlopeProgression
import SlopeLarge
import SlopeSmall
import DyadicSlack

/-! The two narrow ends and the whole middle on the same odd input. -/
namespace Slope
open Finset Filter Real Probe PowerStatement JointStatement SlopeStatement
open BinaryLayer Spread
open scoped Classical
noncomputable section
variable {a b δ : ℝ} {n h k K : ℕ}

lemma edge_count {R : ℕ → Prop} (odd : Odd n) (ht : H n = h) (p : 1 ≤ k) (fit : k+2 ≤ h)
    (wide : 4*K ≤ h) (dk : (K:ℝ) ≤ δ*h) (bp : 0 < b) (bl : b ≤ 1) (dp : 0 < δ)
    (ok : prepared R b δ h K n) (edge : k ≤ K ∨ h-k ≤ K) :
    (b - 8*δ*(K+1)) * size (viable h k n) ≤ size (marked R h k n) := by
  have low : 2^h ≤ n := ht ▸ (show 2^(H n) ≤ n from Nat.pow_log_le_self 2 odd.pos.ne')
  rcases edge with left|right
  · exact small bp bl dp p left wide dk odd low ok
  refine le_trans ?_ (large bp bl dp fit right wide odd low ok)
  apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
  linarith only [dp,mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) K)]

lemma truthful (h k n : ℕ) : marked Squarefree h k n = good h k n := by
  ext t
  simp only [marked,good,mem_filter]

lemma edges (odd : Odd n) (ht : H n = h) (p : 1 ≤ k) (fit : k+2 ≤ h)
    (wide : 4*K ≤ h) (dk : (K:ℝ) ≤ δ*h) (bp : 0 < b) (bl : b ≤ 1) (dp : 0 < δ)
    (ok : ready b δ h K n) (edge : k ≤ K ∨ h-k ≤ K) :
    b - 8*δ*(K+1) ≤ fraction k n := by
  have den : 0 < (D k n:ℝ) := by
    have hi := DyadicEdge.denom (h:=h-1) odd (by omega) k
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ h-1)).trans_le hi
  rw [fraction,le_div_iff₀ den,Buffer.possible odd,JointStatement.same,LayerStatement.wins_eq,ht]
  have e := edge_count (R:=Squarefree) odd ht p fit wide dk bp bl dp ok edge
  rw [truthful] at e
  exact e

theorem below (sm : a < ShiftGap.Envelope.θ) :
    ExceptionQuestion.atMost (total (deficit a)) (28/43) := by
  rcases le_or_gt a 0 with na|ap
  · exact trivial_case na
  obtain ⟨b,ab,bt⟩ := exists_between sm
  have bp := ap.trans ab
  have bl : b ≤ 1 := bt.le.trans (small_cover.trans (by norm_num))
  have pos := sub_pos.mpr (sm.trans_le upper)
  obtain ⟨K,_,mid⟩ := RangeStatement.uniform _ pos
  let δ : ℝ := (b-a)/(8*(K+1))
  have dp : 0 < δ := div_pos (sub_pos.mpr ab) (by positivity)
  have eq : b - 8*δ*(K+1) = a := by
    have e := div_mul_cancel₀ (b-a) (show (8:ℝ)*(K+1) ≠ 0 by positivity)
    unfold δ;linarith only [e]
  refine combine (R:=Squarefree) (b:=b) (δ:=δ) (K:=K) mid (fun _ e => many K dp bt e) ?_
  obtain ⟨L,lt⟩ := exists_nat_gt ((K:ℝ)/δ)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (4*K)] with h hl big
  intro n m trouble ok
  have dk : (K:ℝ) ≤ δ*h := (div_le_iff₀' dp).mp (lt.le.trans (Nat.cast_le.mpr hl))
  obtain ⟨odd,k,p,fit,defect⟩ := trouble
  have ht := actual_height m odd
  rw [ht] at fit
  by_cases edge : k ≤ K ∨ h-k ≤ K
  · have win := edges odd ht p fit big dk bp bl dp ok edge
    rw [eq] at win
    exact False.elim (defect.not_ge win)
  push Not at edge
  refine ⟨k,by omega,by omega,Or.inr ?_⟩
  exact lt_of_lt_of_le (by linarith only [defect] :
    8/π^2-a < -(fraction k n - 8/π^2)) (neg_le_abs _)

#print axioms edge_count
#print axioms edges
#print axioms below
end
end Slope
