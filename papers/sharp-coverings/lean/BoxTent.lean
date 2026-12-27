import BoxBinary

namespace Protected
open Finset Real
noncomputable section

def width (s : ℝ) := 2 * (1 - exp (-(s*log 2)))⁻¹

lemma width_pos {s : ℝ} (hs : 0 < s) : 0 < width s := by
  have g := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos hs (log_pos (by norm_num : (1:ℝ) < 2)))))
  unfold width
  positivity

lemma tents {s : ℝ} (hs : 0 < s) (t : ℕ) (u : Finset ℕ) :
    (∑ i ∈ u, tent s t i) ≤ width s := by
  let r := exp (-(s*log 2))
  have hr : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos hs (log_pos (by norm_num : (1:ℝ) < 2))))
  have low : 0 < r := exp_pos _
  have geom (v : Finset ℕ) : ∑ i ∈ v, r^i ≤ (1-r)⁻¹ := by
    have h := hasSum_geometric_of_lt_one low.le hr
    rw [←h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)
  rw [← sum_filter_add_sum_filter_not u (fun i => t ≤ i)]
  have left : Set.InjOn (fun i => i-t) (↑(u.filter (fun i => t ≤ i)) : Set ℕ) := by
    intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp at e
    omega
  have right : Set.InjOn (fun i => t-i) (↑(u.filter (fun i => ¬ t ≤ i)) : Set ℕ) := by
    intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp at e
    omega
  change _ ≤ 2 * (1-r)⁻¹
  rw [two_mul]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (geom ((u.filter (fun i => t ≤ i)).image (fun i => i-t)))
    rw [sum_image left]
    refine sum_congr rfl fun i hi => ?_
    have g := (mem_filter.mp hi).2
    unfold tent r
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr g)),←exp_nat_mul,Nat.cast_sub g,mul_comm]
  · refine le_trans (le_of_eq ?_) (geom ((u.filter (fun i => ¬ t ≤ i)).image (fun i => t-i)))
    rw [sum_image right]
    refine sum_congr rfl fun i hi => ?_
    have g := (lt_of_not_ge (mem_filter.mp hi).2).le
    unfold tent r
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr g)),neg_sub,←exp_nat_mul,Nat.cast_sub g,mul_comm]

theorem binary_total {A : Axis} (ha : Legal A 2) {b s : ℝ} (hb : Budget b)
    (hs : 0 < s) (hs' : 4*s ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, pair b s 2 A i j) ≤ 2 * width s ^ 2 := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => binary_pair ha hb hs hs' i j).trans ?_
  simp_rw [←mul_sum,←sum_mul]
  rw [←sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => (exp_pos _).le)) (tents hs A.cost (range n)) 2) (by norm_num)

theorem binary_new {A : Axis} (ha : Legal A 2) {b s : ℝ} (hb : Budget b)
    (hs : 0 < s) (hs' : 4*s ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, single b s 2 A (i+1)) ≤ width s := by
  refine (sum_le_sum fun i _ => binary_single ha hb hs hs' (i+1)).trans ?_
  have z := tents hs A.cost (range (n+1))
  rw [sum_range_succ'] at z
  exact le_trans (le_add_of_nonneg_right (exp_pos _).le) z

lemma width_le {s : ℝ} (hs : 0 < s) :
    width s ≤ 2 * (1+1/(s*log 2)) := by
  have g := mul_pos hs (log_pos (by norm_num : (1:ℝ) < 2))
  have e := exp_pos (s*log 2)
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos g))
  unfold width
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←one_div, div_le_iff₀ h,exp_neg]
  field_simp
  linarith [add_one_le_exp (s*log 2)]

#print axioms binary_total
#print axioms binary_new
end
end Protected
