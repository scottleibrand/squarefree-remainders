import DefectGrid
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.PSeries

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

variable {B R n m p : ℕ} {J U S : Finset ℕ}

def prodP (U : Finset ℕ) := ∏ p ∈ U, p
def active (S : Finset ℕ) (n p : ℕ) := ∃ a ∈ S, n ≡ a [MOD p^2]

lemma lock (pr : ∀ p ∈ U, Nat.Prime p) (same : ∀ p ∈ U, n ≡ m [MOD p^2]) :
    n ≡ m [MOD (prodP U)^2] := by
  unfold prodP
  rw [←prod_pow]
  induction U using Finset.induction_on with
  | empty => rw [prod_empty];exact Nat.modEq_one
  | @insert p U no ih =>
    rw [prod_insert no]
    have hp := pr p (mem_insert_self ..)
    have c : Nat.Coprime (p^2) (∏ q ∈ U, q^2) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hp (pr q (mem_insert_of_mem hq))).mpr
          (by rintro rfl; contradiction)).pow 2 2
    exact (Nat.modEq_and_modEq_iff_modEq_mul c).mp ⟨same p (mem_insert_self ..),
      ih (fun q hq => pr _ (mem_insert_of_mem hq)) fun q hq => same _ (mem_insert_of_mem hq)⟩

lemma once (u : n ∈ Ioc B (B+R)) (w : m ∈ Ioc B (B+R)) (big : R ≤ p)
    (eq : n ≡ m [MOD p]) : n = m := by
  obtain ⟨i,j⟩ := mem_Ioc.mp u
  obtain ⟨x,y⟩ := mem_Ioc.mp w
  by_contra bad
  rcases lt_or_gt_of_ne bad with a|a
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt a) eq.dvd'
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt a) eq.symm.dvd'
  omega

lemma labels (win : J ⊆ Ioc B (B+R)) (pr : ∀ p ∈ U, Nat.Prime p)
    (big : R ≤ (prodP U)^2) (h : ∀ n ∈ J, ∀ p ∈ U, active S n p) :
    J.card ≤ S.card ^ U.card := by
  have get (n : J) (p : U) : ∃ a : S, n.val ≡ a.val [MOD p.val^2] := by
    obtain ⟨a,ha,k⟩ := h _ n.property _ p.property
    exact ⟨⟨a,ha⟩,k⟩
  choose f g using get
  have inj : Function.Injective f := by
    intro n m eq
    refine Subtype.ext (once (win n.property) (win m.property) big (lock pr ?_))
    intro p hp
    have z := g n ⟨p,hp⟩
    rw [eq] at z
    exact z.trans (g m ⟨p,hp⟩).symm
  simpa using Fintype.card_le_of_injective _ inj

#print axioms labels
end
end Defect
