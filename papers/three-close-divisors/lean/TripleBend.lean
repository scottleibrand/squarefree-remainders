import TripleSharpLower
namespace TripleEntropy
open Real Finset
noncomputable section

lemma atMode : entropy (2/3) = log 3 := by
  rw [← curved (by norm_num : (0:ℝ)<2/3) (by norm_num)]
  have e : penalty (2/3) = 0 := by unfold penalty; norm_num
  rw [e,slope]
  norm_num

/-- Using only the mode in the first 3 floor(n/3) coordinates costs
at most 2 log 3 beyond the half-log term, even before the bend. -/
theorem plateau {n k : ℕ} (hn : 3 ≤ n) (hk : 2*n ≤ 3*k) :
    n*log 3 - log n/2 - (4+2*log 3) ≤ log (hard n k) := by
  let m := n/3
  have hm : 0 < m := by unfold m;omega
  have a : 3*m ≤ n := by unfold m;omega
  have b : 2*m ≤ k := by unfold m;omega
  have step : hard (3*m) (2*m) ≤ hard n k := by
    apply le_trans (b:=∑ j ∈ range (2*m+1), words n j)
    · apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j a :
        ((3*m).choose j:ℝ) ≤ n.choose j) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by unfold words;positivity)
  have eq : ((2*m:ℕ):ℝ) = (↑(3*m:ℕ):ℝ)*(2/3) := by push_cast; ring
  have low := hardWall (by omega : 0 < 2*m) (by omega : 2*m<3*m) eq
  rw [atMode] at low
  have pos := pos_of_mul_pos_left ((exp_pos _).trans_le
    (reverseGain (by omega : 0 < 2*m) (by omega : 2*m<3*m) eq)) (sqrt_nonneg _)
  have le := log_le_log pos step
  have q := log_le_log (by positivity : (0:ℝ)<↑(3*m:ℕ)) (by exact_mod_cast a : (↑(3*m:ℕ):ℝ) ≤ n)
  have z : (n:ℝ) ≤ (↑(3*m:ℕ):ℝ)+2 := by exact_mod_cast (show n ≤ 3*m+2 by unfold m;omega)
  linarith only [mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<3)).le,low,q,le]

theorem interior {n k : ℕ} (hk : 0 < k) {δ : ℝ} (hd : 0 < δ) (ds : δ ≤ 1/10)
    (l : (3/2+δ)*k ≤ (n:ℝ)) (u : (n:ℝ) ≤ 1.59*k) :
    δ*capped n k * √(n:ℝ) ≤ 8 * exp 2 * exp (n*entropy ((k:ℝ)/n)) := by
  have pk : (0:ℝ)<k := by positivity
  have gap := mul_pos hd pk
  have kn : k<n := by exact_mod_cast (by linarith : (k:ℝ)<n)
  have pn : (0:ℝ)<n := by linarith
  have lo : 4/7 ≤ (k:ℝ)/n := (le_div_iff₀ pn).mpr (by linarith)
  have hi : (k:ℝ)/n ≤ 2/3 := (div_le_iff₀ pn).mpr (by linarith)
  have left : (k:ℝ) ≤ (1-δ)*(2*((n:ℝ)-k+1)) := by
    have v := mul_le_mul_of_nonneg_left l (show 0 ≤ 1-δ by linarith)
    nlinarith only [v,mul_nonneg gap.le (show 0 ≤ 1-2*δ by linarith),ds]
  have right : 4*((n:ℝ)-k) ≤ 3*(1-δ)*(k+1) := by nlinarith
  have z := logGain hk kn (mul_div_cancel₀ (k:ℝ) pn.ne').symm lo hi
    (by linarith : 0 ≤ 1-δ) left right
  rw [show 1-(1-δ)=δ by ring] at z
  exact z.trans (by gcongr;linarith)
end
end TripleEntropy
#print axioms TripleEntropy.plateau
#print axioms TripleEntropy.interior
