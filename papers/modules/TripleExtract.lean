import TripleGraph

/-! Embed the two unequal column blocks in a common degree bound. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def pad {d : ℕ} (g : Fin d → ℤ) (i : Fin (d+2)) :=
  if h : i.val < d then g ⟨i.val,h⟩ else 0

lemma pad_val (g : Fin d → ℤ) (x : ℤ) :
    val (pad g) x = ∑ a, x^a.val*g a := by
  rw [val,Fin.sum_univ_add (a:=d) (b:=2)]
  simp [pad]

lemma extract (hp : 0 < H) (b : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H)
    (sg : ShortKernel.singular S (fun i => row d (x i) (y i))) : Graph x y S (d+1) := by
  have h (i) (hi : i ∈ S) (j : Idx d) : (row d (x i) (y i) j).natAbs ≤ H^(d+2) := by
    obtain ⟨u,w⟩ := b i hi
    apply (bound_row u w j).trans
    rcases j with a|a
    · rw [bounds]
      exact Nat.pow_le_pow_right hp (by omega)
    rw [bounds,← pow_succ]
    exact Nat.pow_le_pow_right hp a.isLt
  obtain ⟨v,vn,_,zero⟩ := ShortKernel.short (pow_pos hp _) h sg
  let g (a : Fin d) := v (.inl a)
  let f (a : Fin (d+2)) := -v (.inr a)
  refine ⟨f,pad g,?_,?_⟩
  · by_contra! bad
    apply vn
    funext j
    rcases j with i|i
    · have e := congrFun bad.2 (Fin.castAdd 2 i)
      simpa [pad,g] using e
    exact neg_eq_zero.mp (congrFun bad.1 i)
  intro i hi
  have t := zero i hi
  rw [Fintype.sum_sum_type] at t
  rw [pad_val]
  apply eq_neg_of_add_eq_zero_left t |>.trans
  rw [val,sum_mul,← sum_neg_distrib]
  exact sum_congr rfl (fun j _ => by simp only [row,f];ring)

end PairBound.Triple
