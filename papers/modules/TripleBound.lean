import TripleDiv

/-! Absolute size versus modular divisibility. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

def bounds (d U W : ℕ) : Idx d → ℕ
  | .inl i => U^i.val
  | .inr i => U^i.val*W

def tri (d : ℕ) := d*(d-1)/2
def cost (d U W : ℕ) :=
  (d+(d+2)).factorial * (U^(tri d+tri (d+2))*W^(d+2))

lemma product (d U W : ℕ) :
    (∏ i, bounds d U W i) = U^(tri d+tri (d+2))*W^(d+2) := by
  have e (n) : (∏ i : Fin n, U^i.val) = U^tri n := by
    rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,tri]
  rw [Fintype.prod_sum_type]
  simp only [bounds,prod_mul_distrib,e,prod_const,card_univ,Fintype.card_fin,pow_add,mul_assoc]

lemma bound_row {x y : ℤ} (hx : x.natAbs ≤ U) (hy : y.natAbs ≤ W) (b : Idx d) :
    (row d x y b).natAbs ≤ bounds d U W b := by
  rcases b with a|a
  · rw [row,bounds,Int.natAbs_pow]
    exact Nat.pow_le_pow_left hx _
  rw [row,bounds,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) hy

lemma absolute (A : Matrix (Idx d) (Idx d) ℤ)
    (cap : ∀ a b, (A a b).natAbs ≤ bounds d U W b) : A.det.natAbs ≤ cost d U W := by
  have h := ShortKernel.column_bound A (fun j => (bounds d U W j:ℤ))
    (fun a b => by rw [← Int.natCast_natAbs];exact_mod_cast cap a b)
  rw [← Int.natCast_natAbs,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    ← Nat.cast_prod,product] at h
  unfold cost
  exact_mod_cast h

theorem singular (u : ∀ i ∈ S, (x i).natAbs ≤ U) (w : ∀ i ∈ S, (y i).natAbs ≤ W)
    (con : ∀ i ∈ S, (L:ℤ) ∣ (m+x i)^2*y i-z) (small : cost d U W < L^d) :
    ShortKernel.singular S (fun i => row d (x i) (y i)) := by
  intro A f
  have dv : (L:ℤ)^d ∣ A.det := by
    apply det_dvd (m:=m) (z:=z)
    intro a
    obtain ⟨i,hi,e⟩ := f a
    exact ⟨x i,y i,e,con i hi⟩
  have h : A.det.natAbs ≤ cost d U W := by
    apply absolute
    intro a b
    obtain ⟨i,hi,e⟩ := f a
    rw [show A a = row d (x i) (y i) from e]
    exact bound_row (u i hi) (w i hi) b
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero dv ne
  rw [Int.natAbs_pow,Int.natAbs_natCast] at le
  exact small.not_ge (le.trans h)

end PairBound.Triple
