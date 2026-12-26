import TerminalCapacity

/-! An ordinary positive representative of a negative target. Either
representative used by the two parts of the proof gives identical tests.
For different prime cutoffs use one representative at the larger cutoff. -/
namespace Terminal
open Finset TerminalStatement Representation
open scoped Classical
noncomputable section
variable {B A L y p q : ℕ} {w : List ℕ}

lemma product_eq (B : ℕ) : product B = modulus B := by
  have eq : (Ioc 2 B).filter Nat.Prime = primes B := by
    ext p
    rw [mem_filter,mem_Ioc,prime_mem]
    exact ⟨fun ⟨⟨l,h⟩,pr⟩ => ⟨⟨pr,l⟩,h⟩,fun ⟨⟨pr,l⟩,h⟩ => ⟨⟨l,h⟩,pr⟩⟩
  rw [product,modulus,eq]

lemma added (B y : ℕ) : y+opposite B y = 2*modulus B*(y+1) := by
  rw [opposite,product_eq,Nat.add_sub_of_le]
  exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by have := modulus_pos B;omega))

lemma opposite_odd (B : ℕ) (yo : Odd y) : Odd (opposite B y) := by
  have e := added B y
  rw [mul_assoc] at e
  rw [Nat.odd_iff] at yo ⊢
  omega

lemma zero (B y : ℕ) : y+opposite B y ≡ 0 [MOD modulus B] := by
  rw [added]
  exact (dvd_mul_of_dvd_left (dvd_mul_left ..) _).modEq_zero_nat

lemma common_opp (le : B ≤ A) (T k y : ℕ) :
    model B T k (opposite B y) = model B T k (opposite A y) := by
  apply periodic
  exact Nat.ModEq.add_left_cancel' y ((zero B y).trans
    (Nat.ModEq.of_dvd (modulus_dvd le) (zero A y)).symm)

lemma criterion (pr : p.Prime) (o : 2 < p) (l : p ≤ B) (q y : ℕ) :
    q ≡ opposite B y [MOD p^2] ↔ p^2 ∣ y+q := by
  have z := Nat.ModEq.of_dvd (divides ⟨pr,o⟩ l) (zero B y)
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (h.add_left y).trans z,fun h => Nat.ModEq.add_left_cancel' y (h.trans z.symm)⟩

lemma change (le : y ≤ PlusRow.pad B L) :
    safe B (PlusRow.pad B L-y) = safe B (opposite B y) := by
  funext w
  apply propext
  have same (p : ℕ) (pr : p.Prime) (o : 2 < p) (l : p ≤ B) :
      shift w ≡ PlusRow.pad B L-y [MOD p^2] ↔ shift w ≡ opposite B y [MOD p^2] :=
    (PlusRow.neg pr.pos (l.trans (Nat.le_add_left ..)) le _).trans (criterion pr o l _ _).symm
  exact ⟨fun f p pr o l h => f p pr o l ((same p pr o l).mpr h),
    fun f p pr o l h => f p pr o l ((same p pr o l).mp h)⟩

lemma safe_win (B : ℕ) (h : PlusRow.win y w) : safe B (opposite B y) w := by
  intro p pr o l hit
  have d := (criterion pr o l _ _).mp hit
  rw [pow_two] at d
  exact Nat.squarefree_iff_prime_squarefree.mp h p pr d

#print axioms common_opp
#print axioms change
end
end Terminal
