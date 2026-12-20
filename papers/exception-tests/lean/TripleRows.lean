import TwinSylvester

/-! The column transformation for (m+x)^2 y ≡ z (mod L).
We retain two low powers of y without any divisibility claim. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

abbrev Idx (d : ℕ) := Fin d ⊕ Fin (d+2)
def row (d : ℕ) (x y : ℤ) : Idx d → ℤ
  | .inl a => x^a.val
  | .inr a => x^a.val*y

def upper (d : ℕ) (z : ℤ) : Matrix (Fin d) (Fin (d+2)) ℤ :=
  Matrix.of fun a b => if h : 2 ≤ b.val then
    if a = ⟨b.val-2,by omega⟩ then -z else 0 else 0

def lower (d : ℕ) (m : ℤ) : Matrix (Fin (d+2)) (Fin (d+2)) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) +
    if h : 2 ≤ b.val then
      (if a = ⟨b.val-1,by omega⟩ then 2*m else 0) +
      (if a = ⟨b.val-2,by omega⟩ then m^2 else 0)
    else 0

def change (d : ℕ) (m z : ℤ) : Matrix (Idx d) (Idx d) ℤ :=
  Matrix.fromBlocks 1 (upper d z) 0 (lower d m)

lemma triangular (d : ℕ) (m : ℤ) : (lower d m).IsUpperTriangular := by
  intro a b h
  change b < a at h
  simp only [lower,of_apply,Fin.ext_iff]
  split_ifs <;> omega

lemma unimodular (d : ℕ) (m z : ℤ) : (change d m z).det = 1 := by
  rw [change,det_fromBlocks_zero₂₁,det_one,one_mul,det_of_isUpperTriangular (triangular d m)]
  apply prod_eq_one
  intro a _
  simp only [lower,of_apply,Fin.ext_iff,ite_true]
  split_ifs <;> omega

lemma column (x y m z : ℤ) (b : Fin (d+2)) (h : 2 ≤ b.val) :
    ∑ a, row d x y a * change d m z a (.inr b) =
      x^(b.val-2) * ((m+x)^2*y-z) := by
  simp only [Fintype.sum_sum_type,change,fromBlocks_apply₁₂,fromBlocks_apply₂₂,upper,lower,
    of_apply,row,dite_eq_left h,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,Fintype.sum_ite_eq']
  rw [show x^b.val = x^(b.val-2)*x^2 by rw [← pow_add,Nat.sub_add_cancel h],
    show x^(b.val-1) = x^(b.val-2)*x by rw [← pow_succ,show b.val-2+1 = b.val-1 by omega]]
  ring

end PairBound.Triple
