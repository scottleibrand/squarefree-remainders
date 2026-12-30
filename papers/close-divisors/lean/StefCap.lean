import StefJoin
import StefBlocks
namespace StefGrid
open Real Finset StefOrder StefWalk
noncomputable section
def height (t i : ℕ) := (i:ℝ)*log 3-t
def wall (h t i : ℕ) := (h:ℝ)-height t i
def gate (h B n t i j : ℕ) (m : ℝ) :=
  if top (height t i) m ≤ h then bridge B b0 (wall h) n t i j else 0

lemma gateNN {j B : ℕ} (hj : j ≤ B) (h n t i : ℕ) (m : ℝ) :
    0 ≤ gate h B n t i j m := by
  unfold gate
  split
  · exact (bridge_bounds bpos.le _ _ _ _ hj).1
  · exact le_rfl

lemma gate_step {j B : ℕ} (hj : j ≤ B) (h n t i : ℕ) (m : ℝ) (S : Finset ℕ) :
    ∑ k ∈ S, mass b0 k * gate h B n (t+1) (i+k) j (top (height t i) m) ≤
      gate h B (n+1) t i j m := by
  let u := top (height t i) m
  let f := fun l => edge b0 (wall h) t i l * bridge B b0 (wall h) n (t+1) l j
  have nn (l) : 0 ≤ f l :=
    mul_nonneg (edge_bounds bpos.le _ _ _).1 (bridge_bounds bpos.le _ _ _ _ hj).1
  by_cases a : u ≤ h
  · rw [gate,ite_eq_left a,bridge]
    refine le_trans (b:=∑ l ∈ S.image (i+·), f l) ?_ ?_
    · rw [sum_image (fun k _ l _ e => Nat.add_left_cancel e)]
      apply sum_le_sum
      intro k _
      rw [gate]
      split
      next z =>
        have x : 0 ≤ wall h t i := sub_nonneg.mpr
          ((le_max_left _ _).trans ((le_max_right _ _).trans a))
        have y : 0 ≤ wall h (t+1) (i+k) := sub_nonneg.mpr
          ((le_max_left _ _).trans ((le_max_right _ _).trans z))
        simp [f,edge,x,y,free]
      next => rw [mul_zero];exact nn _
    · rw [← sum_filter_of_ne (p:=fun l => l ∈ range (B+1))]
      · exact sum_le_sum_of_subset_of_nonneg (fun l hl => (mem_filter.mp hl).2) (fun l _ _ => nn l)
      intro l _ ne
      by_contra e
      have lt : j < l := by simp at e;omega
      have b := bridge_bounds (H:=wall h) bpos.le n (t+1) l j hj
      rw [free,ite_eq_right (not_le.mpr lt)] at b
      exact ne (by simp [f,le_antisymm b.2 b.1])
  · rw [gate,ite_eq_right a]
    apply sum_nonpos
    intro k _
    have z : ¬top (height (t+1) (i+k)) u ≤ h := fun e =>
      a ((le_max_right _ _).trans ((le_max_right _ _).trans e))
    rw [gate,ite_eq_right z,mul_zero]

def ends (N h : ℕ) := (range (N+h+1)).filter fun j => |height N j| ≤ h
def pay (h : ℕ) := exp ((1-(h:ℝ))/1000)
def bill (N H n t i : ℕ) (m : ℝ) :=
  ∑ h ∈ range (H+1), pay h * ∑ j ∈ ends N h, gate h (N+h) n t i j m

lemma gl : 1 < log 3 := by linarith [log_three_gt_d9]
lemma ej {N h j : ℕ} (a : j ∈ ends N h) : j ≤ N+h := by
  simpa using (mem_filter.mp a).1

lemma final_bill (N H i : ℕ) (m : ℝ) :
    path 0 (height N i) m ≤ exp (-((H:ℝ)/1000)) + bill N H 0 N i m := by
  let z := top (height N i) m + |height N i|
  have nn h : 0 ≤ ∑ j ∈ ends N h, gate h (N+h) 0 N i j m :=
    sum_nonneg fun _ hj => gateNN (ej hj) _ _ _ _ _
  rw [path]
  by_cases a : z ≤ H
  · let h := ⌈z⌉₊
    have hi : h ∈ range (H+1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr a))
    have b : z ≤ h := Nat.le_ceil _
    have q : 0 ≤ top (height N i) m := le_max_left _ _
    have w : |height N i| ≤ h := (le_add_of_nonneg_left q).trans b
    have r : top (height N i) m ≤ h := (le_add_of_nonneg_right (abs_nonneg _)).trans b
    have hi' : i ∈ ends N h := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),w⟩
      have d := (le_abs_self _).trans w
      unfold height at d
      have g := mul_le_mul_of_nonneg_left gl.le (Nat.cast_nonneg (α:=ℝ) i)
      have e : (i:ℝ) ≤ N+(h:ℝ) := by linarith
      exact_mod_cast e
    apply le_add_of_nonneg_of_le (exp_pos _).le
    unfold bill
    apply le_trans _ (single_le_sum (f:=fun l => pay l * ∑ j ∈ ends N l, gate l (N+l) 0 N i j m)
      (fun l _ => mul_nonneg (exp_pos _).le (nn l)) hi)
    have e : 1 ≤ ∑ j ∈ ends N h, gate h (N+h) 0 N i j m := by
      apply le_trans _ (single_le_sum (f:=fun j => gate h (N+h) 0 N i j m)
        (fun j hj => gateNN (ej hj) _ _ _ _ _) hi')
      simp [gate,r,bridge]
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ pay h from (exp_pos _).le) e)
    have k : (h:ℝ) < z+1 := Nat.ceil_lt_add_one (add_nonneg q (abs_nonneg _))
    unfold z at k
    exact exp_le_exp.mpr (by linarith)
  · apply le_add_of_le_of_nonneg
    · unfold z at a
      exact exp_le_exp.mpr (by linarith)
    · exact sum_nonneg fun l _ => mul_nonneg (exp_pos _).le (nn l)

lemma bound_bill (N H n t i : ℕ) (m : ℝ) (e : t+n=N) :
    path n (height t i) m ≤ exp (-((H:ℝ)/1000)) + bill N H n t i m := by
  induction n generalizing t i m with
  | zero =>
    simp only [Nat.add_zero] at e
    subst t
    exact final_bill _ _ _ _
  | succ n ih =>
    let u := top (height t i) m
    rw [path]
    apply (weighted bpos.le (fun k => path_bds n (loc 1 (height t i) k) u)).1.tsum_le_of_sum_le
    intro S
    apply le_trans (b:=∑ k ∈ S, mass b0 k *
      (exp (-((H:ℝ)/1000)) + bill N H n (t+1) (i+k) u))
    · apply sum_le_sum
      intro k _
      rw [show loc 1 (height t i) k = height (t+1) (i+k) by unfold loc height;push_cast;ring]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ (by omega)) (mn bpos.le k)
    simp only [mul_add,sum_add_distrib]
    apply add_le_add
    · rw [← sum_mul]
      apply mul_le_of_le_one_left (exp_pos _).le
      exact (law b0).summable.sum_le_tsum S (fun i _ => mn bpos.le i) |>.trans (law b0).tsum_eq.le
    · unfold bill
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro h _
      simp_rw [← mul_assoc, mul_comm (mass b0 _) (pay h), mul_assoc]
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (gate_step (ej hj) h n t i m S) (exp_pos _).le

#print axioms bound_bill
end
end StefGrid
