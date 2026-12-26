import RosterMoment
import RosterWidth
import RosterSample
import RosterPick

/-! A single short list witnesses many hard inputs. Its independent-model
cost and the transfer error pay for the entire original list, regardless
of that list's length. -/
namespace Roster
open Finset Filter Real TowellStatement RosterStatement
open scoped Classical
noncomputable section
variable {P S U T V : Finset ℕ} {X W : ℕ} {η M A C D α ε e x : ℝ}

def comparison (X : ℕ) (P : Finset ℕ) (C e : ℝ) :=
  ∀ S : Finset ℕ, S.card ≤ Nat.log 2 X → ∀ M : ℝ, ∀ V : Finset ℕ,
    (∀ n ∈ V, n ≤ X ∧ Odd n ∧ (∀ s ∈ S, s < n) ∧ M < weight (seen P S n)) →
    (V.card:ℝ) ≤ (X:ℝ)*model P S (costly M) + C*(X:ℝ)^(28/43+e)

lemma shrink (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) {u : ℝ} (ep : 0 < u) (el : u ≤ 1) (le : u ≤ η)
    (cp : 0 < C) (dp : 0 < D) (mp : 0 < M)
    (high : M < (W.factorial:ℝ)) (fit : W ≤ Nat.log 2 X)
    (cut : exp (D*W) ≤ u^W * (A*M^e))
    (price : ∀ T : Finset ℕ, model P T (costly M) ≤ exp (D*T.card)/M^α)
    (sampled : comparison X P C e) :
    ((exceptions X P S η M).card:ℝ) ≤ A*M^e * ((X:ℝ)/M^α + C*(X:ℝ)^(28/43+e)) := by
  let U := exceptions X P S η M
  have h (n) (m : n ∈ U) : difficult P S u M n := by
    intro E hm cost
    have z := (mem_filter.mp m).2.2.2 E hm cost
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (by positivity)) z
  obtain ⟨T,t,c,V,v,l,w⟩ := pick pr ep el high h
  have tested := sampled T (c.trans fit) M V (by
    intro n m
    obtain ⟨i,odd,lo,_⟩ := mem_filter.mp (v m)
    exact ⟨(mem_Icc.mp i).2,odd,fun _ y => lo _ (t y),w n m⟩)
  have rate : model P T (costly M) ≤ (u^W * (A*M^e)) / M^α := by
    refine (price T).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) dp.le)).trans cut
  have one := (one_le_exp_iff.mpr (show 0 ≤ D*W by positivity)).trans cut
  apply le_of_mul_le_mul_left _ (show 0 < u^W by positivity)
  refine l.trans (tested.trans ?_)
  apply (add_le_add (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg X))
    (le_mul_of_one_le_left (show 0 ≤ C*(X:ℝ)^(28/43+e) by positivity) one)).trans_eq
  ring

#print axioms shrink
end
end Roster
