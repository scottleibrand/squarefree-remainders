import PairEndRows
import SlopeConclusion

/-! For every success fraction strictly below the one-power threshold,
the labelled comparison carries its exponent over to all counts at once.
The claim has the same denominator and the same exceptional event as
SlopeStatement. The threshold itself is unchanged. -/
namespace PairEnd
open Slope Finset Filter Real Probe PowerStatement JointStatement SlopeStatement
open BinaryLayer Spread TowellAllStatement
open scoped Classical
noncomputable section

theorem all_weights {z : ℝ} (floor : 423/709 ≤ z) (law : PairInput.Labelled z)
    {a : ℝ} (sm : a < ShiftGap.Envelope.θ) :
    ExceptionQuestion.atMost (total (deficit a)) z := by
  rcases le_or_gt a 0 with na|ap
  · intro β _
    refine ⟨1,by norm_num,fun X _ => ?_⟩
    have no (n : ℕ) : ¬ deficit a n := by
      rintro ⟨_,k,_,_,lt⟩
      exact (lt.trans_le na).not_ge (by unfold JointStatement.fraction; positivity)
    simp only [total,no,filter_false,card_empty,Nat.cast_zero]
    positivity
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
  have pr : ∀ X, ∀ p ∈ pool X, p.Prime ∧ 2 < p :=
    fun _ _ m => (TowellComparison.pool_mem.mp m).2
  have tiny := (line_tail dp bt).mono
    (fun L w W sz => w W sz _ (pr (2^(L+1))))
  refine unite (R:=Squarefree) (b:=b) (δ:=δ) (K:=K) floor mid
    (fun _ ep => join_rows K ep (fun _ hp =>
      row_cost (by linarith only [floor]) law pool pr squarefree_display tiny hp)) ?_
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

theorem simultaneous (a : ℝ) (sm : a < ShiftGap.Envelope.θ) :
    ExceptionQuestion.atMost (total (deficit a)) (5/8) :=
  all_weights (by norm_num) PairInput.five_eighths sm

#print axioms all_weights
#print axioms simultaneous
end
end PairEnd
