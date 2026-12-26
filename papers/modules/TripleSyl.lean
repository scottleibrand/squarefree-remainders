import TripleFlat

/-! The univariate Sylvester matrix. Singular matrices give a lower
degree pair of polynomials. Nonsingular ones give a common multiple
of every value taken by the denominator. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]

abbrev Size (d : ℕ) := d+1+(d+1)
abbrev Index (d : ℕ) := Fin (Size d)

def shift (F : Coeff (d+1)) (i : Fin (d+1)) (j : Index d) : ℤ :=
  if e : i.val ≤ j.val ∧ j.val-i.val < d+1+1 then F ⟨j.val-i.val,e.2⟩ else 0

def syl (F G : Coeff (d+1)) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of (Fin.addCases (motive:=fun _ => Index d → ℤ) (shift F) (shift G))

def pw (d : ℕ) (t : ℤ) (i : Index d) := t^i.val

lemma shift_eval (F : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    ∑ j, shift F i j * pw d t j = t^i.val * val F t := by
  let f : Fin (d+1+1) → Index d := fun k => ⟨i.val+k.val,by unfold Size;omega⟩
  have inj : Function.Injective f := by
    intro a b e
    simp only [f,Fin.mk.injEq,Nat.add_left_cancel_iff,Fin.val_inj] at e
    exact e
  let A := univ.image f
  have zero (j : Index d) (_ : j ∈ univ) (hj : j ∉ A) : shift F i j * pw d t j = 0 := by
    unfold shift
    split
    next e =>
      exact False.elim (hj (mem_image.mpr ⟨⟨j.val-i.val,e.2⟩,mem_univ _,Fin.ext
        (Nat.add_sub_of_le e.1)⟩))
    exact zero_mul _
  rw [← sum_subset (subset_univ A) zero]
  unfold A
  rw [sum_image inj.injOn,val,mul_sum]
  apply sum_congr rfl
  intro k _
  have h : shift F i (f k) = F k := by simp [shift,f];omega
  rw [h]
  simp only [pw,f,pow_add]
  ring

lemma eval_left (F G : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    (syl F G *ᵥ pw d t) (Fin.castAdd (d+1) i) = t^i.val*val F t := by
  simpa only [syl,mulVec,of_apply,Fin.addCases_left,dotProduct] using shift_eval F i t

lemma eval_right (F G : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    (syl F G *ᵥ pw d t) (Fin.natAdd (d+1) i) = t^i.val*val G t := by
  simpa only [syl,mulVec,of_apply,Fin.addCases_right,dotProduct] using shift_eval G i t

lemma divides {F G : Coeff (d+1)} {x y : ℤ} (g : val G x = val F x*y) :
    val F x ∣ (syl F G).det := by
  have v (j : Index d) : val F x ∣ 1*(syl F G *ᵥ pw d x) j := by
    induction j using Fin.addCases with
    | left i => rw [one_mul,eval_left];exact dvd_mul_left ..
    | right i => rw [one_mul,eval_right,g];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  simpa [pw] using Twins.adj_div _ _ v 0

lemma small_syl {F G : Coeff (d+1)} (b : ∀ i, (F i).natAbs ≤ H)
    (c : ∀ i, (G i).natAbs ≤ H) :
    (syl F G).det.natAbs ≤ (Size d).factorial*H^(Size d) := by
  apply le_trans (ShortKernel.determinant _ H ?_)
  · simp only [Index,Fintype.card_fin,le_refl]
  intro i j
  induction i using Fin.addCases with
  | left i =>
    simp only [syl,of_apply,Fin.addCases_left,shift]
    split
    · exact b _
    simp
  | right i =>
    simp only [syl,of_apply,Fin.addCases_right,shift]
    split
    · exact c _
    simp

end PairBound.Triple
