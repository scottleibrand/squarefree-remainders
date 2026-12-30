import StefCap
namespace StefGrid
open Real Finset StefOrder StefWalk Filter Topology
noncomputable section

lemma count_ends (N h : ℕ) : (ends N h).card ≤ 2*h+1 := by
  by_cases a : (ends N h).Nonempty
  · let i := (ends N h).min' a
    have hi : i ∈ ends N h := min'_mem _ _
    have le (j) (hj : j ∈ ends N h) : i ≤ j := min'_le _ _ hj
    apply le_trans (b:=(range (2*h+1)).card) _ (card_range _).le
    apply card_le_card_of_injOn (fun j => j-i)
    · intro j hj
      have x := (abs_le.mp (mem_filter.mp hi).2).1
      have y := (abs_le.mp (mem_filter.mp hj).2).2
      unfold height at x y
      have z : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast le j hj
      have w : (j:ℝ) ≤ i + 2*(h:ℝ) := by nlinarith [gl]
      have e : j ≤ i + 2*h := by exact_mod_cast w
      exact mem_range.mpr (by dsimp;omega)
    · intro j hj k hk he
      have := le j hj
      have := le k hk
      dsimp at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp a]

lemma lin (h : ℕ) : linearCeiling b0 (log 3) (wall h) := by
  have : wall h = fun (t i : ℕ) => (h:ℝ) - log 3*((i:ℝ)-t*b0) := by
    funext t i
    unfold wall height b0
    have nz : log 3 ≠ 0 := by linarith [gl]
    field_simp
  rw [this]
  apply ceiling

lemma sz {N l : ℕ} (hl : N ≤ 6*l) {x : ℝ} (hx : (l:ℝ)/2 ≤ x) :
    √(N:ℝ) ≤ 4*√x := by
  have h : (N:ℝ) ≤ 6*l := by exact_mod_cast hl
  have hn : 0 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) l]
  nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),sq_sqrt hn,sqrt_nonneg x,
    sqrt_nonneg (N:ℝ)]

lemma one_end {N h j : ℕ} (hn : 6 ≤ N) (hj : j ∈ ends N h) :
    gate h (N+h) N 0 0 j 0 ≤ 150000*((h:ℝ)+6)^2/(N:ℝ)^((3:ℝ)/2) := by
  let l := N/3
  let r := N-l-l
  have he : l+(l+r)=N := by unfold r l;omega
  have hl : 0 < l := by unfold l;omega
  have hr : 0 < r := by omega
  have bl : 1/2 ≤ b0 := by
    unfold b0
    have := gl
    rw [le_div_iff₀ (by linarith : 0 < log 3)]
    linarith [log_three_lt_d9]
  have bu : b0 ≤ 1 := by
    unfold b0
    rw [div_le_iff₀ (by linarith [gl] : 0 < log 3)]
    linarith [gl]
  have a : 0 ≤ wall h 0 0 := by simp [wall,height]
  have z := abs_le.mp (mem_filter.mp hj).2
  have b : 0 ≤ wall h (l+l+r) j := by
    rw [add_assoc,he];exact sub_nonneg.mpr z.2
  have W := threeBlocks (lin h) bl bu
    (by simpa [abs_of_pos (by linarith [gl] : 0 < log 3)] using gl.le)
    (by rw [abs_of_pos (by linarith [gl] : 0 < log 3)];linarith [log_three_lt_d9])
    hl hl hr (Nat.zero_le _) (ej hj) a b
  rw [he,add_assoc,he] at W
  rw [gate,ite_eq_left (by simp [top,height])]
  apply W.trans
  have hd : (N:ℝ)^((3:ℝ)/2) = √(N:ℝ)*√(N:ℝ)*√(N:ℝ) := by
    rw [show (3:ℝ)/2=1/2+1/2+1/2 by norm_num,rpow_add (by positivity),rpow_add (by positivity),sqrt_eq_rpow]
  rw [hd]
  have w : wall h N j + 6 ≤ 2*((h:ℝ)+6) := by unfold wall;linarith
  rw [show wall h 0 0 = (h:ℝ) by simp [wall,height]]
  have p : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have q := bpos
  rw [div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_iff₀ (by positivity) (by positivity) |>.mpr
  have u := sz (N:=N) (l:=l) (by unfold l;omega) (x:=(l:ℝ)) (by linarith)
  have v := sz (N:=N) (l:=l) (by unfold l;omega) (x:=l*b0) (by nlinarith)
  have t := sz (N:=N) (l:=r) (by unfold r l;omega) (x:=(r:ℝ)) (by linarith)
  have aux := mul_le_mul (mul_le_mul u v (by positivity) (by positivity)) t
    (by positivity) (by positivity)
  rw [add_assoc,he] at b
  calc
    _ ≤ (33*((h:ℝ)+6)*(1*(33*(2*((h:ℝ)+6))))) *
        ((4*√(l:ℝ))*(4*√(l*b0))*(4*√(r:ℝ))) := by
      apply mul_le_mul _ aux (by positivity) (by positivity)
      gcongr
    _ ≤ _ := by ring_nf;gcongr <;> norm_num

def cost (h : ℕ) := pay h * ((2*(h:ℝ)+1)*(150000*((h:ℝ)+6)^2))

lemma cost_nn (h) : 0 ≤ cost h := by unfold cost pay;positivity

lemma finite_cost : Summable cost := by
  have a (k : ℕ) := summable_pow_mul_exp_neg_nat_mul k (show (0:ℝ)<1/1000 by norm_num)
  have b := ((((a 3).mul_left 2).add ((a 2).mul_left 25)).add
    ((a 1).mul_left 84)).add ((a 0).mul_left 36)
  apply (b.mul_left (150000*exp (1/1000))).congr
  intro h
  simp only [cost,pay]
  rw [show (1-(h:ℝ))/1000=1/1000+-(1/1000)*(h:ℝ) by ring,exp_add]
  ring

lemma bill_le (N H : ℕ) (hn : 6 ≤ N) :
    bill N H N 0 0 0 ≤ (∑' h, cost h)/(N:ℝ)^((3:ℝ)/2) := by
  apply le_trans _ (div_le_div_of_nonneg_right
    (finite_cost.sum_le_tsum (range (H+1)) (fun i _ => cost_nn i)) (by positivity))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro h _
  have q := sum_le_sum (s:=ends N h) (fun _ hj => one_end hn hj)
  rw [sum_const,nsmul_eq_mul] at q
  have ec : ((ends N h).card:ℝ) ≤ 2*(h:ℝ)+1 := by exact_mod_cast count_ends N h
  unfold cost
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_right ec
    (by positivity))) (exp_pos _).le

theorem decay_verified : Decay := by
  have z := finite_cost.le_tsum 0 (fun i _ => cost_nn i)
  refine ⟨_,lt_of_lt_of_le (show 0 < cost 0 by unfold cost pay;positivity) z,?_⟩
  filter_upwards [eventually_ge_atTop 6] with N hN
  have e : Tendsto (fun H : ℕ => exp (-((H:ℝ)/1000))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<1000))
  have f := e.add_const ((∑' h, cost h)/(N:ℝ)^((3:ℝ)/2))
  rw [zero_add] at f
  apply ge_of_tendsto f
  exact Eventually.of_forall fun H => by
    have r := bound_bill N H N 0 0 0 (by omega)
    rw [show height 0 0 = 0 by simp [height]] at r
    exact r.trans (add_le_add le_rfl (bill_le N H hN))

#print axioms decay_verified
end
end StefGrid
