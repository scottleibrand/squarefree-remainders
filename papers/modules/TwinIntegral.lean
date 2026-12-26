import TwinBound

/-! Column scalings for arbitrary unequal ranges of q and r. -/
namespace PairBound.Twins
open Finset Matrix

def rescale (D E M : ℕ) (p : Point) : Point :=
  ⟨↑(M*E)*p.u,D*p.v,↑(M*E:ℕ)^2*p.r,(D:ℤ)^2*p.s⟩

def multiplier4 (D L : ℤ) : Fin 4 → ℤ := ![D^3,D^2*L,D*L^2,L^3]
def multiplier6 (D L : ℤ) : Fin 6 → ℤ :=
  ![D^4,D^3*L,D^2*L^2,D^2*L^2,D*L^3,L^4]

lemma scale4 (D E M : ℕ) (p : Point) (j : Fin 4) :
    row4 (rescale D E M p) j = multiplier4 D ↑(M*E:ℕ) j * row4 p j := by
  fin_cases j <;> simp [row4,multiplier4,rescale] <;> ring

lemma scale6 (D E M : ℕ) (p : Point) (j : Fin 6) :
    row6 (rescale D E M p) j = multiplier6 D ↑(M*E:ℕ) j * row6 p j := by
  fin_cases j <;> simp [row6,multiplier6,rescale] <;> ring

lemma det_scale {κ : Type} [DecidableEq κ] [Fintype κ]
    (A : Matrix κ κ ℤ) (w : κ → ℤ) (W : Matrix κ κ ℤ) (one : W.det = 1)
    (B : Matrix κ κ ℤ)
    (h : ∀ i j, ∑ k, (w k*A i k)*W k j = B i j) :
    B.det = (∏ k, w k)*A.det := by
  have e : B = Matrix.of (fun i k => w k*A i k) * W :=
    Matrix.ext (fun i j => (h i j).symm)
  rw [e,Matrix.det_mul,one,mul_one,det_mul_row]

lemma integral4 (D E M : ℕ) (c : ℤ) (p : Fin 4 → Point) :
    (Matrix.of (fun i => centered4 c (rescale D E M (p i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^6*(Matrix.of (fun i => row4 (p i))).det := by
  have m : ∏ j, multiplier4 D ↑(M*E:ℕ) j = (↑(M*(D*E):ℕ):ℤ)^6 := by
    simp [multiplier4,Fin.prod_univ_succ];ring
  rw [← m]
  apply det_scale _ _ _ (det4 c)
  intro i j
  simp only [Matrix.of_apply,← scale4]
  exact columns4 ..

lemma integral6 (D E M : ℕ) (c : ℤ) (p : Fin 6 → Point) :
    (Matrix.of (fun i => centered6 c (rescale D E M (p i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^12*(Matrix.of (fun i => row6 (p i))).det := by
  have m : ∏ j, multiplier6 D ↑(M*E:ℕ) j = (↑(M*(D*E):ℕ):ℤ)^12 := by
    simp [multiplier6,Fin.prod_univ_succ];ring
  rw [← m]
  apply det_scale _ _ _ (det6 c)
  intro i j
  simp only [Matrix.of_apply,← scale6]
  exact columns6 ..

end PairBound.Twins
