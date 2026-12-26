import PairEnergyPack

/-! Fourth-moment inequality on the actual set of solutions.
The two terms separate repeated-coordinate costs from the full
translation count in a common interval of length 2Z. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

lemma per_aux (pr : 1 < l) (hi : l ≤ 2*Q) (co : q.Coprime l)
    (nd : ∀ x ∈ A, l.Coprime x) (ok : ∀ x ∈ A, h x ∈ Icc 1 H) (Z : ℕ) :
    Z*A.card^4 ≤ 16384*Z*H^2*Q^4 +
      32*H*Q^3 * ∑ f ∈ Ico 1 l, Z*(relevant h (part q l f A)).card := by
  have sub (f : ℕ) (x : ℕ) (hx : x ∈ part q l f A) : h x ∈ Icc 1 H :=
    ok _ (mem_filter.mp hx).1
  calc
    _ ≤ Z*((2*Q)^3 * ∑ f ∈ Ico 1 l,
        (1024*H^2 + 4*H*(relevant h (part q l f A)).card)) :=
      Nat.mul_le_mul_left _ ((partition pr co nd).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left hi _)
          (sum_le_sum (fun f _ => local_bound (sub f)))))
    _ = Z*((2*Q)^3 * ((Ico 1 l).card * (1024*H^2) +
        4*H * ∑ f ∈ Ico 1 l, (relevant h (part q l f A)).card)) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
    _ ≤ Z*((2*Q)^3 * ((2*Q) * (1024*H^2) +
        4*H * ∑ f ∈ Ico 1 l, (relevant h (part q l f A)).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ ((show (Ico 1 l).card ≤ l by simp).trans hi)) _))
    _ = _ := by rw [← mul_sum]; ring

theorem result : estimate := by
  intro q Q Z H L A t h gap aux bound nd tu sol
  have packed := pack_bound gap aux nd bound tu (fun x hx => (sol x hx).2)
  calc
    _ = ∑ _ ∈ L, Z*A.card^4 := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ ∑ l ∈ L, (16384*Z*H^2*Q^4 +
        32*H*Q^3 * ∑ f ∈ Ico 1 l, Z*(relevant h (part q l f A)).card) := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨pr,_,hi,co⟩ := aux l hl
      exact per_aux pr hi co (nd l hl) (fun x hx => (sol x hx).1) Z
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
      exact Nat.add_le_add (by apply le_of_eq; ring) (Nat.mul_le_mul_left _ packed)

#print axioms result
end
end PairEnergy
