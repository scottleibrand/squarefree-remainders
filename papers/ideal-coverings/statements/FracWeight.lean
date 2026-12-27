import FracMake
import FracCount

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]
variable {S : Finset ℕ} {I : ℕ → Ideal R} {J : Ideal R} [Fintype (R ⧸ J)]
variable (T : Chart S I) (r : ℕ → R) (h : ∀ i ∈ S, J ≤ I i) (b : R ⧸ J)

def charge (β : ℝ) (P : Ideal R) := 1 + (log (absNorm P))^β/(absNorm P : ℝ)

def mu (β : ℝ) (A : Ideal R) := ∏ P ∈ support A, charge β P

def bill (β : ℝ) (S : Finset ℕ) (I : ℕ → Ideal R) :=
  ∑ i ∈ S, mu β (I i)/(absNorm (I i) : ℝ)

namespace Chart

lemma prime_charge (β : ℝ) {p : ℕ} (hp : p < T.m) :
    charge β (T.P p) = 1 + (T.model r h b).tariff β p := by
  have q : (2 : ℝ) ≤ absNorm (T.P p) := by exact_mod_cast prime_size (T.prime p hp)
  unfold charge
  rw [Real.rpow_def_of_pos (log_pos (by linarith : (1:ℝ) < absNorm (T.P p))),mul_comm]
  rfl

lemma row_charge (e : T.exactSupport) (β : ℝ) {i : ℕ} (hi : i ∈ S) :
    (T.model r h b).row ((T.model r h b).tariff β) i = mu β (I i)/(absNorm (I i):ℝ) := by
  unfold mu
  rw [← e i hi,prod_image (T.inj.mono (show (↑((range T.m).filter fun p => T.d i p ≠ 0) :
    Set ℕ) ⊆ ↑(range T.m) from filter_subset _ _)),prod_filter,← T.size r h b hi]
  have m : (T.model r h b).m = T.m := rfl
  simp only [System.norm,Nat.cast_prod,Nat.cast_pow,System.row,m]
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hm : p < T.m := mem_range.mp hp
  rw [T.prime_charge r h b β hm]
  by_cases z : T.d i p = 0
  · simp [System.rate,cap,model,z]
  simp [System.rate,cap,model,z,Moment.raw,div_eq_mul_inv]

lemma budget (e : T.exactSupport) (β : ℝ) :
    (T.model r h b).weight ((T.model r h b).tariff β) = bill β S I :=
  sum_congr rfl fun _ hi => T.row_charge r h b e β hi

#print axioms budget
end Chart
end
end Protected.IdealBound
