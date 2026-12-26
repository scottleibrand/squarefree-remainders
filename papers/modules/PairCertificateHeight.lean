import PairPoleStatement
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! A degree budget of six requires only the first seven coefficients.
Keep one extra coefficient for the derivative. The deliberately loose
height exponents are absolute constants in the final counting proof. -/
namespace PairCertificate
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F G : Polynomial ℤ} {B i V v e l : ℕ} {z : ℤ}

open PairEnergy

def small (B : ℕ) (F : Polynomial ℤ) (e : ℕ) :=
  ∀ i : ℕ, i ≤ 7 → |F.coeff i| ≤ (B:ℤ)^e

lemma relax (base : 8 ≤ B) (h : small B F e) (le : e ≤ l) : small B F l :=
  fun i m => (h i m).trans (pow_le_pow_right₀ (by omega) le)

lemma product (base : 8 ≤ B) (h : small B F e) (k : small B G l) :
    small B (F*G) (e+l+1) := by
  intro n hn
  rw [coeff_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _x ∈ antidiagonal n, (B:ℤ)^e * (B:ℤ)^l)
  · apply sum_le_sum
    intro x m
    have : x.1+x.2=n := mem_antidiagonal.mp m
    rw [abs_mul]
    exact mul_le_mul (h _ (by omega)) (k _ (by omega)) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,← pow_add,pow_succ,mul_comm _ (B:ℤ)]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

lemma square (base : 8 ≤ B) (h : small B F e) : small B (F^2) (e+e+1) := by
  rw [sq]
  exact product base h h

lemma total (base : 8 ≤ B) (h : small B F e) (k : small B G e) :
    small B (F+G) (e+1) := by
  intro i m
  rw [coeff_add,pow_succ,mul_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h i m) (k i m)).trans
    (by rw [← two_mul];exact mul_le_mul_of_nonneg_right (by omega) (by positivity)))

lemma difference (base : 8 ≤ B) (h : small B F e) (k : small B G e) :
    small B (F-G) (e+1) := by
  rw [sub_eq_add_neg]
  exact total base h (fun i m => by rw [coeff_neg,abs_neg];exact k i m)

lemma one_factor (base : 8 ≤ B) {a : ℕ} (ha : a ≤ B) : small B (pole a) 1 := by
  intro i _
  rw [pole,coeff_sub,coeff_C,coeff_X,pow_one]
  split <;> split <;> rw [abs_le] <;> omega

lemma two (base : 8 ≤ B) : small B 2 1 := by
  intro i _
  rw [show (2:Polynomial ℤ) = C (2:ℤ) by simp,coeff_C,pow_one]
  split <;> rw [abs_le] <;> omega

lemma second (base : 8 ≤ B) {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) : small B (Q2 a b) 14 :=
  relax base (difference base (square base (one_factor base hb)) (square base (one_factor base ha)))
    (by decide)

lemma third (base : 8 ≤ B) {a b c : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) :
    small B (Q3 a b c) 14 := by
  have x := one_factor base ha
  have y := one_factor base hb
  have z := one_factor base hc
  have u := product base (two base) (square base (product base y z))
  have v := square base (product base x z)
  have w := square base (product base x y)
  exact relax base (difference base (difference base u (relax base v (by decide)))
    (relax base w (by decide))) (by decide)

lemma fourth (base : 8 ≤ B) {a b c d : ℕ} (ha : a ≤ B) (hb : b ≤ B)
    (hc : c ≤ B) (hd : d ≤ B) : small B (Q4 a b c d) 14 := by
  have h {x y z : ℕ} (i : x ≤ B) (j : y ≤ B) (k : z ≤ B) :=
    square base (product base (product base (one_factor base i) (one_factor base j))
      (one_factor base k))
  exact difference base (difference base (total base (h hb hc hd) (h ha hc hd))
    (relax base (h ha hb hd) (by decide))) (relax base (h ha hb hc) (by decide))

theorem height {Z : ℕ} {n : Quad} (base : 8 ≤ B) (le : 2*Z ≤ B)
    (mem : n ∈ quads (Icc 1 (2*Z))) : small B (P n) 14 := by
  simp only [quads,mem_product,mem_Icc] at mem
  obtain ⟨a,b,c,d⟩ := And.intro (mem.1.1.2.trans le) (And.intro (mem.1.2.2.trans le)
    (And.intro (mem.2.1.2.trans le) (mem.2.2.2.trans le)))
  unfold P
  dsimp only
  split_ifs
  · exact third base a c d
  · exact third base c a b
  · exact second base b d
  · exact second base b c
  · exact second base a d
  · exact second base a c
  exact fourth base a b c d

#print axioms height
end
end PairCertificate
