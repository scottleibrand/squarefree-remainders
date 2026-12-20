import TwinZero

/-! Center once more, independently, in the congruence class of
the slope. This center is applied to the original integral rows. -/
namespace PairBound.Mixed
open Twins Matrix Finset

structure Pad (G N c : ℤ) (x : Point) : Prop where
  low : N ∣ G
  high : G ∣ N^2
  unit : IsCoprime N x.v
  slope : N ∣ delta c x
  error : G ∣ err x

variable {G N c : ℤ} {x : Point}

lemma Pad.main (a : Pad G N c x) : G ∣ rest c x :=
  dvd_add a.error (dvd_mul_of_dvd_left (a.high.trans (pow_dvd_pow_of_dvd a.slope 2)) _)

lemma Pad.tail (a : Pad G N c x) : N ∣ last c x :=
  dvd_add (a.low.trans a.main)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a.slope _) _) _)

def factors4 (G N : ℤ) : Fin 4 → ℤ := ![1,N,G,N^2]
def factors6 (G N : ℤ) : Fin 6 → ℤ := ![1,N,N^2,G,N*G,N^3]

lemma Pad.each4 (a : Pad G N c x) (j : Fin 4) : factors4 G N j ∣ centered4 c x j := by
  fin_cases j
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left a.slope _
  · change G ∣ centered4 c x 2
    apply (a.unit.pow_left.of_isCoprime_of_dvd_left a.high).dvd_of_dvd_mul_left
    rw [id4a]
    exact a.main
  change N^2 ∣ centered4 c x 3
  apply (a.unit.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [id4b,sq]
  exact mul_dvd_mul a.slope a.tail

lemma Pad.each6 (a : Pad G N c x) (j : Fin 6) : factors6 G N j ∣ centered6 c x j := by
  fin_cases j
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a.slope _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd a.slope 2) _
  · exact a.error
  · change N*G ∣ centered6 c x 4
    apply (a.unit.mul_left (a.unit.pow_left.of_isCoprime_of_dvd_left a.high)).dvd_of_dvd_mul_left
    rw [id6a]
    exact mul_dvd_mul a.slope a.main
  change N^3 ∣ centered6 c x 5
  apply (a.unit.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [id6b,pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd a.slope 2) a.tail

lemma columns_dvd {κ : Type} [DecidableEq κ] [Fintype κ] (f : κ → ℤ) (A W : Matrix κ κ ℤ)
    (one : W.det = 1) (columns : ∀ i j, f j ∣ (A*W) i j) : (∏ j, f j) ∣ A.det := by
  choose u hu using columns
  have e : A*W = Matrix.of fun i j => f j*Matrix.of u i j :=
    Matrix.ext (fun i j => hu i j)
  have g := congrArg Matrix.det e
  rw [det_mul,one,mul_one,det_mul_row f (Matrix.of u)] at g
  exact ⟨_,g⟩

lemma local4 {p : Fin 4 → Point} (a : ∀ i, Pad G N c (p i)) :
    G*N^3 ∣ (Matrix.of fun i => row4 (p i)).det := by
  have e : ∏ j, factors4 G N j = G*N^3 := by simp [factors4,Fin.prod_univ_succ]; ring
  rw [← e]
  apply columns_dvd _ _ _ (det4 c)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns4 c (p i) j).symm ▸ (a i).each4 j

lemma local6 {p : Fin 6 → Point} (a : ∀ i, Pad G N c (p i)) :
    G^2*N^7 ∣ (Matrix.of fun i => row6 (p i)).det := by
  have e : ∏ j, factors6 G N j = G^2*N^7 := by simp [factors6,Fin.prod_univ_succ]; ring
  rw [← e]
  apply columns_dvd _ _ _ (det6 c)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns6 c (p i) j).symm ▸ (a i).each6 j

end PairBound.Mixed
