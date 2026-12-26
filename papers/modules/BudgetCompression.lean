import BudgetScale

/-! A linearly growing budget in bits is enough at either end, however
small its coefficient. This compares each input with its own finite list. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

open TowellAllStatement (pool)
open RosterStatement (exceptions)

theorem compressed (gp : 0 < γ) (ep : 0 < η) (w : ℕ → ℕ)
    (shape : ∀ h, w h ≤ K ∨ h-w h ≤ K) : rare (error γ η w) := by
  let d := min γ (1/4)
  have dp : 0 < d := lt_min gp (by norm_num)
  have ds : d ≤ 1/4 := min_le_right ..
  obtain ⟨C,cp,u⟩ := individual ep dp ds
  refine bands cp (show 0 < 1-d/4 by linarith) (by linarith) ?_
  filter_upwards [u,Slope.absorb K (show 0 < d/4 by positivity)] with h rate reserve
  let x := (2:ℝ)^h
  let F (s) := exceptions (2^(h+1)) (pool (2^(h+1))) (upto h (w h) s) η (x^d)
  let V := layer h (w h)
  have one : 1 ≤ x := one_le_pow₀ (by norm_num)
  have sum : band (error γ η w) h ≤ ∑ s ∈ V, ((F s).card:ℝ) := by
    have cut := by_prefix (h:=h) ep (γ:=γ) (rpow_le_rpow_of_exponent_le one (min_le_left ..))
      (one_le_rpow one dp.le) w
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card cut).trans card_biUnion_le)
  have q : (V.card:ℝ) ≤ x^(d/4) := (polynomial (shape h)).trans reserve
  refine sum.trans ((sum_le_sum (fun s _ => rate (upto h (w h) s))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq
  rw [show 1-d/4 = d/4 + (1-d/2) by ring,rpow_add (by positivity)]
  unfold x
  ring

lemma available (gp : 0 < γ) (ep : 0 < η) (w : ℕ → ℕ)
    (shape : ∀ h, w h ≤ K ∨ h-w h ≤ K)
    {F : ℕ → Prop} (loss : rare F)
    (base : ∀ n, Odd n → 2*r+1 ≤ H n → ¬F n →
      ∀ P, Good P → weight P ≤ ((2:ℝ)^(H n))^γ → a+η ≤ legalScore P (w (H n)) n) :
    rare (fun n => Odd n ∧ 2*r+1 ≤ H n ∧ fraction (w (H n)) n < a) := by
  apply smaller (both loss (compressed gp ep w shape))
  rintro n ⟨odd,ht,low⟩
  by_cases y : F n
  · exact Or.inl y
  refine Or.inr ⟨odd,fun P pr cost => ?_⟩
  exact (add_lt_add_left low η).trans_le (base n odd ht y P pr cost)

#print axioms compressed
#print axioms available
end
end Budget
