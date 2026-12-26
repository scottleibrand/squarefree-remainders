import ScreenStatement
import TerminalConclusion

/-! Coupling by the same set of exponents bounds every event by the
probability that the set of prime square divisors changes. -/
namespace Screen
open Finset ScreenStatement PowerStatement JointStatement BinaryLayer Spread
open scoped Classical
noncomputable section
variable {A B k n : ℕ} {P Q R : ℕ → Prop} {η : ℝ}

lemma integral (P : ℕ → Prop) (k n : ℕ) :
    sampleRate P k n = (∑ s ∈ eligibleSets k n, flag (P (n-value s))) / D k n := by
  rw [flag_sum]
  rfl

lemma monotone (imp : ∀ x, P x → Q x) (k n : ℕ) : sampleRate P k n ≤ sampleRate Q k n := by
  rw [integral,integral]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro s _
  by_cases h : P (n-value s)
  · rw [yes h,yes (imp _ h)]
  rw [no h]
  exact nn _

lemma couple (k n : ℕ) (agree : ∀ y, ¬R y → (P y ↔ Q y)) :
    |sampleRate P k n - sampleRate Q k n| ≤ sampleRate R k n := by
  rw [integral,integral,integral,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (D k n)),
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro s _
  let y := n-value s
  by_cases h : R y
  · rw [yes h,abs_le]
    constructor <;> linarith only [nn (P y),nn (Q y),flag_le_one (P y),flag_le_one (Q y)]
  rw [show P (n-value s) = Q (n-value s) from propext (agree y h),sub_self,abs_zero]
  exact nn _

theorem comparison_all : comparison := by
  intro B k n E
  apply couple
  intro y h
  have eq : hits y = fun p => p ≤ B ∧ hits y p := by
    funext p
    exact propext ⟨fun hit => ⟨le_of_not_gt (fun gt => h ⟨p,gt,hit⟩),hit⟩,And.right⟩
  exact iff_of_eq (congrArg E eq)

lemma fraction_eq (k n : ℕ) : fraction k n = sampleRate Squarefree k n := by
  rw [fraction,same,LayerStatement.wins_eq,sampleRate]
  have eq : (eligibleSets k n).filter (fun s => Squarefree (n-value s)) =
      good (H n) k n := by
    ext s
    rw [eligibleSets,LayerStatement.trials_eq,mem_filter,mem_filter,good,mem_filter]
    exact ⟨fun ⟨⟨m,_⟩,sf⟩ => ⟨m,sf⟩,fun ⟨m,sf⟩ => ⟨⟨m,square.1 _ sf⟩,sf⟩⟩
  rw [← eq]
  congr 4

lemma clean (y : ℕ) : Squarefree y ↔ ∀ p, ¬hits y p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  exact ⟨fun h p ⟨pr,d⟩ => h p pr (by rwa [← sq]),fun h p pr d =>
    h p ⟨pr,by rwa [sq]⟩⟩

theorem ceiling (B k n : ℕ) : fraction k n ≤ truncated B k n := by
  rw [fraction_eq]
  exact monotone (fun y h p _ => (clean y).mp h p) k n

theorem applies (le : A ≤ B) (cost : sampleRate (hitAbove A) k n ≤ η) : approximate B k n η := by
  have small := (monotone (P:=hitAbove B) (Q:=hitAbove A) (by
    rintro y ⟨p,gt,h⟩
    exact ⟨p,le.trans_lt gt,h⟩) k n).trans cost
  refine ⟨small,fun E => (comparison_all B k n E).trans small,ceiling B k n,?_⟩
  have t : |truncated B k n - fraction k n| ≤ sampleRate (hitAbove B) k n := by
    rw [fraction_eq,truncated]
    refine couple k n (fun y no => ?_)
    rw [clean]
    exact ⟨fun a p h => a p (le_of_not_gt fun lt => no ⟨p,lt,h⟩) h,fun h p _ => h p⟩
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (t.trans small))

#print axioms comparison_all
#print axioms applies
end
end Screen
