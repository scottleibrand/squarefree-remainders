import TripleTentRealize
namespace TripleCount.Shape
open Real TripleEntropy Set
noncomputable section

def stop (x : ℝ) := max ((3:ℝ)/2) x
def slope (x : ℝ) := 1/(stop x*(stop x-1))

lemma ends (x : ℝ) : 3/2 ≤ stop x := le_max_left _ _
lemma ord {x y : ℝ} (h : x ≤ y) : stop x ≤ stop y := max_le_max le_rfl h
lemma size {x y : ℝ} (h : x ≤ y) : stop y - stop x ≤ y-x := by
  unfold stop
  rcases le_total (3/2:ℝ) x with k|k
  · rw [max_eq_right k,max_eq_right (k.trans h)]
  · rw [max_eq_left k]
    rcases le_total (3/2:ℝ) y with l|l
    · rw [max_eq_right l];linarith
    · rw [max_eq_left l];linarith

lemma slopeAnti : Antitone slope := by
  intro x y h
  have z := ends x
  apply one_div_le_one_div_of_le (mul_pos (by linarith : 0 < stop x)
    (by linarith : 0 < stop x-1))
  exact mul_le_mul (ord h) (sub_le_sub (ord h) (le_refl 1)) (by linarith) (by linarith [ord h])

lemma slopePos (x : ℝ) : 0 < slope x := by
  have a := ends x
  exact one_div_pos.mpr (mul_pos (by linarith : 0 < stop x) (by linarith))
lemma slopeUp (x : ℝ) : slope x ≤ 2 := by
  have a := ends x
  have l : (3:ℝ)/4 ≤ stop x*(stop x-1) := by nlinarith
  exact (div_le_iff₀ (by linarith : 0 < stop x*(stop x-1))).mpr (by linarith)
lemma slopeLow {x : ℝ} (hx : x ≤ 2) : 1/2 ≤ slope x :=
  le_trans (by norm_num [slope,stop] : 1/2 ≤ slope 2) (slopeAnti hx)

theorem fall {x y : ℝ} (h : x ≤ y) : flatBend x - flatBend y ≤ slope x * (y-x) := by
  let a := stop x
  let b := stop y
  have l : 3/2 ≤ a := ends x
  have k : a ≤ b := ord h
  have p : 0 < a := by linarith
  have q : 0 < b := by linarith
  have pa : 0 < a-1 := by linarith
  have pb : 0 < b-1 := by linarith
  change log (a/(a-1)) - log (b/(b-1)) ≤ _
  rw [←log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [show a/(a-1)/(b/(b-1))-1 = (b-a)/(b*(a-1)) by field_simp;ring]
  refine (div_le_div_of_nonneg_right (size h) (mul_pos q pa).le).trans ?_
  rw [slope,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (mul_pos p pa)
    (mul_le_mul_of_nonneg_right k pa.le)
end
end TripleCount.Shape
#print axioms TripleCount.Shape.fall
#print axioms TripleCount.Shape.slopeAnti
