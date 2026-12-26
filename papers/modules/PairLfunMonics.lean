import PairLfunScore

/-! Finite summation over monic polynomials of a fixed degree.
Multiples of one monic polynomial have a unique monic quotient. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}
variable [Fintype F] {n d : ℕ}

lemma monics_finite (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    {P : F[X] | P.Monic ∧ P.natDegree = n}.Finite := by
  let f := fun (P : F[X]) (i : Fin (n+1)) => P.coeff i.val
  refine Set.Finite.of_injOn (f:=f) (t:=Set.univ) (fun _ _ => Set.mem_univ _) ?_
    Set.finite_univ
  intro P hp Q hq eq
  ext i
  by_cases small : i < n+1
  · exact congrFun eq ⟨i,small⟩
  have a : P.natDegree = n := hp.2
  have b : Q.natDegree = n := hq.2
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

def monics (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (monics_finite F n).toFinset

lemma mem_monics : P ∈ monics F n ↔ P.Monic ∧ P.natDegree = n :=
  Set.Finite.mem_toFinset _

lemma monics_zero (F : Type*) [Field F] [Fintype F] : monics F 0 = {1} := by
  ext P
  rw [mem_monics,mem_singleton]
  exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2,fun e => by simp [e,monic_one]⟩

lemma divisible_image [DecidableEq F] (mp : P.Monic) (deg : P.natDegree = d) (le : d ≤ n) :
    ((monics F n).filter fun Q => P ∣ Q) =
      (monics F (n-d)).image (fun R => P*R) := by
  ext Q
  rw [mem_filter,mem_monics,mem_image]
  constructor
  · rintro ⟨⟨mq,dq⟩,R,rfl⟩
    have mr := mp.of_mul_monic_left mq
    rw [natDegree_mul mp.ne_zero mr.ne_zero] at dq
    exact ⟨R,mem_monics.mpr ⟨mr,by omega⟩,rfl⟩
  rintro ⟨R,hr,rfl⟩
  obtain ⟨mr,dr⟩ := mem_monics.mp hr
  refine ⟨⟨mp.mul mr,?_⟩,dvd_mul_right ..⟩
  rw [natDegree_mul mp.ne_zero mr.ne_zero,deg,dr,Nat.add_sub_of_le le]

#print axioms divisible_image
end
end PairLfun
