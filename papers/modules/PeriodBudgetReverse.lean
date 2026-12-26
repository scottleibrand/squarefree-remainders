import PeriodBudgetBound
import FullConclusion

/-! Only a one-sided estimate on the fixed lower layer is needed.
The full screen gives it at every weight under summability. The
interior screen gives it unconditionally past one absolute weight. -/
namespace PeriodBudget
open BudgetStatement PowerStatement JointStatement ScreenStatement
open Representation (model modulus common_cycle)
noncomputable section
variable {r B : ℕ} {a b η : ℝ}

def gap (r B : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ 2*r+1 ≤ H n ∧ fraction r n + η < truncated B r n

def reliable (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B, Budget.rare (gap r B η)

theorem sufficient (rp : 1 ≤ r) (rel : reliable r) (lt : a < b) (floor : periodic r b) :
    Budget.rare (BudgetStatement.left r a) := by
  let η := (b-a)/3
  have ep : 0 < η := div_pos (sub_pos.mpr lt) (by norm_num)
  obtain ⟨B,paid⟩ := rel η ep
  obtain ⟨N,modelled⟩ := fixed rp (common_cycle B) ep
  apply Budget.smaller (Budget.both (Budget.bounded_height N) paid)
  rintro n ⟨odd,fit,low⟩
  rcases lt_or_ge (H n) N with small|big
  · exact Or.inl small
  refine Or.inr ⟨odd,fit,?_⟩
  have c := (abs_le.mp (modelled n odd big fit)).1
  have f := floor B _ n (common_cycle B) odd
  unfold η at c ⊢
  linarith only [c,f,low,lt]

theorem bridge (rp : 1 ≤ r) (rel : reliable r) : agreement r := by
  intro a
  refine ⟨strict_upper rp,?_⟩
  rintro ⟨b,lt,floor⟩
  obtain ⟨c,lo,hi⟩ := exists_between lt
  exact (Budget.at_left rp a).mpr ⟨c,lo,sufficient rp rel hi floor⟩

lemma first_to_last (full : FullStatement.full) (rp : 1 ≤ r) : reliable r := by
  intro η ep
  obtain ⟨B,_,paid⟩ := full η ep
  have rare : Budget.rare (FullStatement.bad B η) :=
    ⟨2/3,by norm_num,paid (2/3) (by norm_num)⟩
  refine ⟨B,Budget.smaller rare ?_⟩
  rintro n ⟨odd,fit,low⟩
  exact ⟨odd,r,rp,by omega,Or.inr ⟨B,le_rfl,fun ok => low.not_ge ok.2.2.2⟩⟩

theorem summable (mass : FullStatement.finiteMass) (r : ℕ) (rp : 1 ≤ r) : agreement r :=
  bridge rp (first_to_last (FullStatement.result.1.mp mass) rp)

theorem large : ∃ K : ℕ, 2 < K ∧ ∀ r ≥ K, agreement r := by
  obtain ⟨K,kp,control⟩ := ScreenStatement.result.2.2
  refine ⟨K,kp,fun r kr => bridge (by omega) ?_⟩
  intro η ep
  obtain ⟨B,_,paid⟩ := control η ep
  refine ⟨B,Budget.smaller (Budget.interior_rare paid) ?_⟩
  rintro n ⟨_,fit,low⟩
  exact ⟨r,kr,by omega,Or.inr ⟨B,le_rfl,fun ok => low.not_ge ok.2.2.2⟩⟩

#print axioms bridge
#print axioms summable
#print axioms large

end
end PeriodBudget
