import Plane
open Real MeasureTheory
noncomputable section
namespace PeakUpper

def B (x : ℝ) := log (1+x^2)

lemma minor {x : ℝ} (h : 0 < x) : 2*log x ≤ B x := by
  have p := log_le_log (by positivity : 0 < x^2) (show x^2 ≤ 1+x^2 by linarith)
  rw [log_pow] at p
  simpa [B] using p

lemma double (x : ℝ) : B x ≤ B (2*x) ∧ B (2*x) ≤ 2*log 2 + B x := by
  constructor
  · exact log_le_log (by positivity) (by nlinarith [sq_nonneg x])
  · have l := log_le_log (by positivity : 0 < 1+(2*x)^2)
      (show 1+(2*x)^2 ≤ 2^2*(1+x^2) by nlinarith)
    rw [log_mul (by norm_num) (by positivity),log_pow] at l
    simpa [B] using l

lemma mixed {x y : ℝ} (l : -2*y ≤ x) (r : x ≤ 2*y) :
    B x ≤ 2*log 2+B y := by
  apply le_trans _ (double y).2
  exact log_le_log (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)])

lemma decay {t u : ℝ} (hu : 0 < u) (h : u < t) :
    cap (t,u) ≤ 2^((38:ℝ)/81)*t^((-83:ℝ)/81)*u^((-8:ℝ)/9)*(t-u)^((-25:ℝ)/81) := by
  have ht := hu.trans h
  have hd := sub_pos.mpr h
  apply le_trans (min_le_right _ _)
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos ht,rpow_def_of_pos hu,
    rpow_def_of_pos hd,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have m1 : B (2*t+u) ≤ 2*log 2+B (t+u) := mixed (by linarith) (by linarith)
  have m2 : B (2*t-u) ≤ 2*log 2+B (t+u) := mixed (by linarith) (by linarith)
  have m3 : B (t+2*u) ≤ 2*log 2+B (t+u) := mixed (by linarith) (by linarith)
  have m4 : B (t-2*u) ≤ 2*log 2+B (t+u) := mixed (by linarith) (by linarith)
  have mp : 2*log t ≤ B (t+u) := (minor ht).trans
    (log_le_log (by positivity) (by nlinarith))
  simp only [penalty,harmonics,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,div_one,
    show 2*t+2*u=2*(t+u) by ring,show 2*t-2*u=2*(t-u) by ring]
  have q := (double (t+u)).1
  have d := (double (t-u)).1
  have b := (double t).2
  have c := (double u).2
  have e := minor hd
  have f := minor ht
  have g := minor hu
  unfold B at *
  linarith only [m1,m2,m3,m4,mp,q,d,b,c,e,f,g]

#print axioms decay

def left (t u : ℝ) := (1.39*(5/4)*t^((-4:ℝ)/3))*u^((-8:ℝ)/9)
def right (t u : ℝ) := (1.39*2*t^((-155:ℝ)/81))*(t-u)^((-25:ℝ)/81)

lemma split {t u : ℝ} (hu : 0 < u) (h : u < t) :
    cap (t,u) ≤ left t u + right t u := by
  have ht := hu.trans h
  have hd := sub_pos.mpr h
  have aux {x s : ℝ} (hx : t/2 ≤ x) (hs : 0 < s) :
      x^(-s) ≤ 2^s*t^(-s) := by
    calc
      _ ≤ (t/2)^(-s) := rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
      _ = _ := by
        rw [div_rpow ht.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  apply (decay hu h).trans
  unfold left right
  by_cases k : u ≤ t/2
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hp : (2:ℝ)^((25:ℝ)/81) ≤ 5/4 := by
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ 81 (by norm_num)
      rw [← rpow_mul_natCast (by norm_num),show (25:ℝ)/81*↑(81:ℕ)=↑(25:ℕ) by norm_num,rpow_natCast]
      norm_num
    have hm : (t-u)^((-25:ℝ)/81) ≤ 5/4*t^((-25:ℝ)/81) := by
      rw [neg_div]
      exact (aux (by linarith) (by norm_num)).trans (mul_le_mul_of_nonneg_right hp (by positivity))
    calc
      _ ≤ 1.39*t^((-83:ℝ)/81)*u^((-8:ℝ)/9)*(5/4*t^((-25:ℝ)/81)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right FourierCap.dyadic.le
          (by positivity)) (by positivity)) hm (by positivity) (by positivity)
      _ = _ := by
        rw [show (-4:ℝ)/3 = -83/81 + -25/81 by norm_num,rpow_add ht]
        ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have hp : (2:ℝ)^((8:ℝ)/9) ≤ 2 := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (8:ℝ)/9 ≤ 1)
    have hm : u^((-8:ℝ)/9) ≤ 2*t^((-8:ℝ)/9) := by
      rw [neg_div]
      exact (aux (by linarith) (by norm_num)).trans (mul_le_mul_of_nonneg_right hp (by positivity))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 1.39*t^((-83:ℝ)/81)*(2*t^((-8:ℝ)/9)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right FourierCap.dyadic.le (by positivity)) hm
          (by positivity) (by positivity)
      _ = _ := by
        rw [show (-155:ℝ)/81 = -83/81 + -8/9 by norm_num,rpow_add ht]
        ring

#print axioms split
end PeakUpper
