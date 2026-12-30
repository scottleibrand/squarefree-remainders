import StefTest
import StefWalk
/-! A deterministic interpolation of the unit-time walk. No process on
continuous paths is required. -/
namespace StefGrid
open Real Filter Topology StefOrder StefWalk
noncomputable section
def top (y m : ℝ) := max 0 (max y m)
def loc (v y : ℝ) (k : ℕ) := y + k * log 3 - v
def path : ℕ → ℝ → ℝ → ℝ
  | 0, y, m => exp (-(1/1000)*top y m-(1/1000)*|y|)
  | n+1, y, m => ∑' k : ℕ, mass b0 k * path n (loc 1 y k) (top y m)

def chunk (n : ℕ) (v y : ℝ) :=
  ∑' k : ℕ, mass (b0*v) k * path n (loc v y k) (top y y)

lemma bpos : 0 < b0 := by unfold b0;positivity

lemma mn {v : ℝ} (p : 0 ≤ v) (k : ℕ) : 0 ≤ mass v k := by unfold mass;positivity

lemma weighted {u : ℝ} (hu : 0 ≤ u) {f : ℕ → ℝ} (h : ∀ k, 0 < f k ∧ f k ≤ 1) :
    Summable (fun k => mass u k * f k) ∧ 0 < (∑' k, mass u k * f k) ∧
      (∑' k, mass u k * f k) ≤ 1 := by
  have nn (k : ℕ) := mul_nonneg (mn hu k) (h k).1.le
  have le (k : ℕ) := mul_le_of_le_one_right (mn hu k) (h k).2
  have sm := Summable.of_nonneg_of_le nn le (law u).summable
  refine ⟨sm,?_,(sm.tsum_le_tsum le (law u).summable).trans (law u).tsum_eq.le⟩
  have l : 0 < mass u 0 := by simp [mass];positivity
  exact (mul_pos l (h 0).1).trans_le (sm.le_tsum 0 fun k _ => nn k)

lemma path_bds (n : ℕ) (y m : ℝ) : 0 < path n y m ∧ path n y m ≤ 1 := by
  induction n generalizing y m with
  | zero =>
    rw [path]
    exact ⟨exp_pos _,exp_le_one_iff.mpr (by
      have t : 0 ≤ top y m := le_max_left _ _
      linarith only [t,abs_nonneg y])⟩
  | succ n ih =>
    rw [path]
    exact (weighted bpos.le (fun k => ih (loc 1 y k) (top y m))).2

lemma path_sum (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (y m : ℝ) :
    Summable (fun k => mass (b0*v) k * path n (loc v y k) m) :=
  (weighted (mul_nonneg bpos.le hv) (fun k => path_bds n (loc v y k) m)).1

lemma path_cont (n : ℕ) : Continuous (Function.uncurry (path n)) := by
  induction n with
  | zero =>
    change Continuous (fun p : ℝ × ℝ => path 0 p.1 p.2)
    simp only [path,top];fun_prop
  | succ n ih =>
    change Continuous (fun p : ℝ × ℝ => path (n+1) p.1 p.2)
    simp only [path]
    refine continuous_tsum (fun k => continuous_const.mul (ih.comp
      (show Continuous (fun p : ℝ × ℝ => (loc 1 p.1 k,top p.1 p.2)) by
        unfold loc top;fun_prop))) (law b0).summable ?_
    intro k p
    have a := mn bpos.le k
    have b := path_bds n (loc 1 p.1 k) (top p.1 p.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a b.1.le)]
    exact mul_le_of_le_one_right a b.2

lemma path_cmp (n : ℕ) {u v d e : ℝ} (_hd : 0 ≤ d) (he : 0 ≤ e)
    (x y : ℝ) (hx : |x-y| ≤ d) (hy : y ≤ x+e) (hm : v ≤ top x u + e) :
    path n x u ≤ exp (1/1000*(d+e))*path n y v := by
  induction n generalizing x y u v with
  | zero =>
    have l : top y v ≤ top x u + e := by
      have a : 0 ≤ top x u := le_max_left _ _
      have b : x ≤ top x u := le_trans (le_max_left _ _) (le_max_right _ _)
      exact max_le (by linarith) (max_le (by linarith) hm)
    rw [path,path,← exp_add,exp_le_exp]
    have a := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at a
    linarith
  | succ n ih =>
    have sm (z m : ℝ) := (weighted bpos.le
      (fun k => path_bds n (loc 1 z k) (top z m))).1
    rw [path,path,← tsum_mul_left]
    refine (sm _ _).tsum_le_tsum ?_ ((sm _ _).mul_left _)
    intro k
    rw [mul_left_comm (exp _)]
    apply mul_le_mul_of_nonneg_left _ (mn bpos.le _)
    apply ih
    · simpa [loc] using hx
    · unfold loc;linarith
    · have a : 0 ≤ top x u := le_max_left _ _
      have b : x ≤ top x u := le_trans (le_max_left _ _) (le_max_right _ _)
      have c : top x u ≤ top (loc 1 x k) (top x u) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact max_le (by linarith) (max_le (by linarith) (by linarith))

lemma chunk_pos (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : 0 < chunk n v y :=
  (weighted (mul_nonneg bpos.le hv) (fun k => path_bds n (loc v y k) (top y y))).2.1

lemma chunk_shift (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (y z : ℝ) :
    chunk n v y ≤ exp (2/1000*|z-y|) * chunk n v z := by
  unfold chunk
  rw [← tsum_mul_left,show 2/1000*|z-y| = 1/1000*(|z-y|+|z-y|) by ring]
  refine (path_sum _ hv _ _).tsum_le_tsum ?_ ((path_sum _ hv _ _).mul_left _)
  intro k
  rw [mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (mn (mul_nonneg bpos.le hv) _)
  apply path_cmp n (abs_nonneg _) (abs_nonneg _)
  · simp [loc,abs_sub_comm]
  · unfold loc;linarith only [le_abs_self (z-y)]
  · have a : 0 ≤ top (loc v y k) (top y y) := le_max_left _ _
    have b : y ≤ top (loc v y k) (top y y) :=
      le_trans (show y ≤ top y y from le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact max_le (by linarith [abs_nonneg (z-y)]) (max_le (by linarith [le_abs_self (z-y)])
      (by linarith [le_abs_self (z-y)]))

lemma chunk_zero (n : ℕ) (y : ℝ) : chunk n 0 y = path n y (top y y) := by
  rw [chunk,tsum_eq_single 0]
  · simp [loc,mass]
  · intro k hk
    simp [mass,zero_pow hk]

lemma seam (n : ℕ) (y : ℝ) : chunk n 1 y = chunk (n+1) 0 y := by
  rw [chunk_zero,chunk,path]
  have h : top y (top y y) = top y y := by
    simp [top,max_comm]
  rw [h,mul_one]

end
end StefGrid
#print axioms StefGrid.path_cmp
#print axioms StefGrid.seam
