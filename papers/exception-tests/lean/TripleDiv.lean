import TripleRows

/-! The d transformed columns each contribute one factor L. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

def part (d L : ℕ) : Idx d → ℤ
  | .inl _ => 1
  | .inr b => if 2 ≤ b.val then L else 1

lemma factors (d L : ℕ) : ∏ b, part d L b = (L:ℤ)^d := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [part,Fin.val_succ]

lemma column_dvd {A : Matrix (Idx d) (Idx d) ℤ}
    (obs : ∀ a, ∃ x y, A a = row d x y ∧ (L:ℤ) ∣ (m+x)^2*y-z)
    (a b : Idx d) : part d L b ∣ (A * change d m z) a b := by
  rcases b with u|v
  · exact one_dvd _
  by_cases e : 2 ≤ v.val
  · obtain ⟨x,y,eq,dv⟩ := obs a
    rw [Matrix.mul_apply]
    simp only [eq,part,ite_eq_left e,column x y m z v e]
    exact dvd_mul_of_dvd_right dv _
  simp [part,e]

lemma det_dvd {A : Matrix (Idx d) (Idx d) ℤ}
    (obs : ∀ a, ∃ x y, A a = row d x y ∧ (L:ℤ) ∣ (m+x)^2*y-z) :
    (L:ℤ)^d ∣ A.det := by
  choose f hf using column_dvd obs
  have e : A*change d m z = Matrix.of fun a b => part d L b*Matrix.of f a b :=
    Matrix.ext (fun a b => hf a b)
  have g := congrArg Matrix.det e
  rw [det_mul,unimodular,mul_one,det_mul_row (part d L) (Matrix.of f),factors] at g
  exact ⟨_,g⟩

end PairBound.Triple
