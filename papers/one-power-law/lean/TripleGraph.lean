import TripleSyl

/-! Univariate graph relations with degree at most d in the offset x.
When a resultant vanishes one can descend in d on all points where
the old denominator is nonzero. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def Graph (x y : ι → ℤ) (S : Finset ι) (d : ℕ) :=
  ∃ F G : Coeff d, (F ≠ 0 ∨ G ≠ 0) ∧ ∀ i ∈ S, val G (x i) = val F (x i)*y i

lemma descend {F G : Coeff (d+1)} (e : (syl F G).det = 0)
    (line : ∀ i ∈ S, val G (x i) = val F (x i)*y i)
    (nz : ∀ i ∈ S, val F (x i) ≠ 0) : Graph x y S d := by
  obtain ⟨v,vn,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  let A (i : Fin (d+1)) := v (Fin.castAdd (d+1) i)
  let B (i : Fin (d+1)) := -v (Fin.natAdd (d+1) i)
  refine ⟨B,A,?_,?_⟩
  · by_contra! bad
    apply vn
    funext j
    induction j using Fin.addCases with
    | left i => exact congrFun bad.2 i
    | right i => exact neg_eq_zero.mp (congrFun bad.1 i)
  intro i hi
  have r := Matrix.dotProduct_mulVec v (syl F G) (pw d (x i))
  rw [h,zero_dotProduct,dotProduct,Fin.sum_univ_add] at r
  have l : val A (x i)*val F (x i) + -(val B (x i)*val G (x i)) = 0 := by
    refine Eq.trans ?_ r
    simp only [eval_left,eval_right,A,B,val,sum_mul,← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl (fun j _ => by ring)
    exact sum_congr rfl (fun j _ => by ring)
  rw [line i hi] at l
  apply mul_right_cancel₀ (nz i hi)
  linear_combination l

abbrev Sel (d : ℕ) := Fin (d+1) ⊕ Fin (d+1)
def both (d : ℕ) (t u : ℤ) : Sel d → ℤ
  | .inl i => t^i.val
  | .inr i => t^i.val*u

lemma combined (v : Sel d → ℤ) (t u : ℤ) :
    ∑ i, both d t u i*v i =
      val (fun i : Fin (d+1) => v (.inl i)) t -
      val (fun i : Fin (d+1) => -v (.inr i)) t*u := by
  rw [Fintype.sum_sum_type,val,val,sum_mul,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun i _ => by simp only [both]; ring)

lemma Graph.singular (g : Graph x y S d) :
    ShortKernel.singular S (fun i => both d (x i) (y i)) := by
  obtain ⟨F,G,ok,eq⟩ := g
  let v : Sel d → ℤ := Sum.elim G (-F)
  have ne : v ≠ 0 := by
    intro bad
    have f : F = 0 := funext fun i => neg_eq_zero.mp (congrFun bad (.inr i))
    have z : G = 0 := funext fun i => congrFun bad (.inl i)
    exact ok.elim (fun a => a f) (fun a => a z)
  intro A h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,ne,funext fun i => ?_⟩
  obtain ⟨j,hj,e⟩ := h i
  change ∑ a, A i a*v a = 0
  rw [e,combined]
  simp only [v,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_neg,eq j hj,sub_self]

lemma Graph.short (g : Graph x y S d) (hp : 0 < H)
    (bound : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H) :
    ∃ F G : Coeff d, (F ≠ 0 ∨ G ≠ 0) ∧ (∀ i ∈ S, val G (x i) = val F (x i)*y i) ∧
      (∀ i, (F i).natAbs ≤ (Size d).factorial*(H^(d+1))^(Size d)) ∧
      (∀ i, (G i).natAbs ≤ (Size d).factorial*(H^(d+1))^(Size d)) := by
  have b (i) (hi : i ∈ S) (j : Sel d) : (both d (x i) (y i) j).natAbs ≤ H^(d+1) := by
    obtain ⟨u,w⟩ := bound i hi
    rcases j with a|a
    · rw [both,Int.natAbs_pow]
      exact (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right hp a.isLt.le)
    rw [both,Int.natAbs_mul,Int.natAbs_pow,pow_succ]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right hp
      (Nat.le_of_lt_succ a.isLt))) w
  obtain ⟨v,vn,size,zero⟩ := ShortKernel.short (by exact pow_pos hp _) b g.singular
  simp only [Sel,Fintype.card_sum,Fintype.card_fin] at size
  refine ⟨fun i => -v (.inr i),fun i => v (.inl i),?_,?_,?_,fun i => size (.inl i)⟩
  · by_contra! bad
    apply vn
    funext j
    rcases j with i|i
    · exact congrFun bad.2 i
    exact neg_eq_zero.mp (congrFun bad.1 i)
  · intro i hi
    exact sub_eq_zero.mp ((combined v (x i) (y i)).symm.trans (zero i hi))
  intro i
  rw [Int.natAbs_neg];exact size (.inr i)

end PairBound.Triple
