import SlopeStatement
import SlopeUnion
import ProbeBind
import RangeConclusion

/-! Overlap between the two error sets can only help. The middle has
a stronger error exponent, which makes the two end estimates decisive. -/
namespace Slope
open Finset Filter Real Probe PowerStatement SlopeStatement ExceptionQuestion
open scoped Classical
noncomputable section

variable {a b δ C ε β : ℝ} {K h : ℕ} {P Q : ℕ → Prop}

lemma global (cp : 0 < C) (bp : 0 < β)
    (step : ∀ᶠ L : ℕ in atTop, band P L ≤ C*((2:ℝ)^L)^β) :
    ExceptionQuestion.bound (total P) β := by
  let T := C*(2:ℝ)^β
  let F : ℕ → Prop := fun _ => False
  have plus : ∀ᶠ L : ℕ in atTop, band P (L+1) ≤ T*band F L + T*((2:ℝ)^L)^β := by
    obtain ⟨L,u⟩ := eventually_atTop.mp step
    filter_upwards [eventually_ge_atTop L] with l hl
    apply (u (l+1) (by omega)).trans
    rw [pow_succ',mul_rpow (by positivity) (by positivity),← mul_assoc]
    exact le_add_of_nonneg_left (mul_nonneg (by unfold T; positivity) (band_nn ..))
  obtain ⟨D,dp,z⟩ := aggregate_add (by decide : 1 ≤ 1) (by unfold T;positivity) bp plus
  refine ⟨D,dp,fun X xp => ?_⟩
  simpa [F,total] using z X xp

lemma middle (m : few Q) (bp : 423/709 < β) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℕ, band Q h ≤ M*((2:ℝ)^h)^β := by
  obtain ⟨C,cp,u⟩ := m _ (sub_pos.mpr bp)
  refine ⟨C*(2:ℝ)^β,by positivity,fun h => ?_⟩
  have l := u (2^(h+1)) (by positivity)
  rw [add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat,pow_succ' (2:ℝ),
    mul_rpow (by positivity) (by positivity),← mul_assoc] at l
  have sub : Ioc (2^h : ℕ) (2^(h+1)) ⊆ Ioc 0 (2^(h+1)) := Ioc_subset_Ioc_left (Nat.zero_le _)
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter Q sub))).trans l

lemma combine {R : ℕ → Prop} (m : few Q)
    (pay : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      band (fun n => ¬prepared R b δ h K n) h ≤ C*((2:ℝ)^h)^(28/43+ε))
    (test : ∀ᶠ h : ℕ in atTop, ∀ n ∈ Ioc (2^h) (2^(h+1)),
      P n → prepared R b δ h K n → Q n) :
    ExceptionQuestion.atMost (total P) (28/43) := by
  intro β bp
  obtain ⟨C,cp,u⟩ := pay _ (sub_pos.mpr bp)
  obtain ⟨M,mp,w⟩ := middle m (show (423:ℝ)/709 < β by linarith)
  refine global (show 0 < C+M by positivity) (by linarith) ?_
  filter_upwards [test,u] with h l r
  rw [add_sub_cancel] at r
  rw [add_mul]
  let F := fun n => ¬prepared R b δ h K n
  have sub : band P h ≤ band (fun n => F n ∨ Q n) h :=
    band_mono (fun n j p => or_iff_not_imp_left.mpr fun z => l n j p (by simpa [F] using z))
  exact sub.trans ((either_cost h F Q).trans (add_le_add r (w h)))

lemma trivial_case (le : a ≤ 0) : ExceptionQuestion.atMost (total (deficit a)) (28/43) := by
  intro β _
  refine ⟨1,by norm_num,fun X _ => ?_⟩
  have no (n : ℕ) : ¬ deficit a n := by
    rintro ⟨_,k,_,_,lt⟩
    exact (lt.trans_le le).not_ge (by unfold JointStatement.fraction; positivity)
  simp only [total,no,filter_false,card_empty,Nat.cast_zero]
  positivity

#print axioms global
#print axioms middle
#print axioms combine
#print axioms trivial_case
end
end Slope
