import Rate
import GapProject

/-! A bound for absolute values in the signed inclusion-exclusion tree.
The sum estimate works over all odd integers, including the composites. -/
namespace ShiftGap.Branch
open Finset Real
noncomputable section
open scoped Classical

def w (q : ℕ) : ℝ := 1/((q:ℝ)*√(q:ℝ))
def charge (T P : ℕ) : ℝ := 2 / √(T:ℝ) * w P

theorem w_nn (q : ℕ) : 0 ≤ w q := by unfold w;positivity

theorem charge_nn (T P : ℕ) : 0 ≤ charge T P := by unfold charge w;positivity

theorem charge_mul (T P q : ℕ) : charge T (q*P) = charge T P * w q := by
  unfold charge w
  rw [Nat.cast_mul,sqrt_mul (by positivity)]
  ring

theorem middle {x : ℝ} (hx : 1 < x) :
    1/(x*√x) ≤ 1/√(x-1) - 1/√(x+1) := by
  let a := √(x-1)
  let b := √(x+1)
  have pos : 0 < x := by linarith
  have ha : 0 < a := sqrt_pos_of_pos (by linarith)
  have hb : 0 < b := sqrt_pos_of_pos (by linarith)
  have aa : a^2 = x-1 := sq_sqrt (by linarith)
  have bb : b^2 = x+1 := sq_sqrt (by linarith)
  have ab : a*b ≤ x := by nlinarith [sq_nonneg (a-b)]
  have sum : a+b ≤ 2*√x := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_sqrt pos.le]
  have eq : 1/a - 1/b = 2/(a*b*(a+b)) := by
    field_simp
    nlinarith
  change _ ≤ 1/a - 1/b
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul ab sum (by positivity) pos.le]

def oddTail (i : ℕ) := 2*i+5
def tel (i : ℕ) : ℝ := 1/√(2*(i:ℝ)+4)

theorem middle_odd (i : ℕ) : w (oddTail i) ≤ tel i - tel (i+1) := by
  have h := middle (x:=2*(i:ℝ)+5) (by have := Nat.cast_nonneg (α:=ℝ) i;linarith)
  rw [w,oddTail,tel,tel]
  push_cast
  convert h using 1; ring_nf

theorem sum_tail (N : ℕ) :
    ∑ i ∈ range N, w (oddTail i) ≤ 1/2 := by
  calc
    _ ≤ ∑ i ∈ range N, (tel i - tel (i+1)) := sum_le_sum (fun i _ => middle_odd i)
    _ = tel 0 - tel N := sum_range_sub' tel N
    _ ≤ tel 0 := sub_le_self _ (by unfold tel;positivity)
    _ = _ := by
      have h : √(4:ℝ) = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
      norm_num [tel,h,one_div]

theorem three : w 3 + 1/2 ≤ log 2 := by
  have le : 173/100 ≤ √(3:ℝ) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hd : (0:ℝ) < 3*√3 := by positivity
  rw [w]
  push_cast
  have h : (1:ℝ)/(3*√3) ≤ 193/1000 := by rw [div_le_iff₀ hd];linarith
  linarith [log_two_gt_d9]

theorem odd_sum {S : Finset ℕ} (hs : ∀ q ∈ S, Odd q ∧ 2 < q) :
    ∑ q ∈ S, w q ≤ log 2 := by
  let N := (∑ q ∈ S, q) + 1
  let V := (range N).image oddTail
  have sub : S ⊆ insert 3 V := by
    intro q hq
    obtain ⟨⟨i,hi⟩,ge⟩ := hs q hq
    have l : q ≤ ∑ q ∈ S, q := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
    by_cases e : q = 3
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨i-2,mem_range.mpr (by unfold N;omega),by unfold oddTail;omega⟩
  have ne : 3 ∉ V := by
    intro he
    obtain ⟨i,_,eq⟩ := mem_image.mp he
    unfold oddTail at eq
    omega
  calc
    _ ≤ ∑ q ∈ insert 3 V, w q := sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => w_nn q)
    _ = w 3 + ∑ q ∈ V, w q := sum_insert ne
    _ ≤ w 3 + ∑ i ∈ range N, w (oddTail i) := by
      exact add_le_add le_rfl (sum_image_le_of_nonneg (fun q _ => w_nn q))
    _ ≤ w 3 + 1/2 := add_le_add le_rfl (sum_tail N)
    _ ≤ log 2 := three

def over (S : Finset ℕ) := (∏ q ∈ S, (1 + w q)) - 1

theorem over_nn (S : Finset ℕ) : 0 ≤ over S :=
  sub_nonneg.mpr (one_le_prod₀ (fun q _ => le_add_of_nonneg_right (w_nn q)))

theorem over_small {S : Finset ℕ} (hs : ∀ q ∈ S, Allowed q) : over S ≤ 1 := by
  have le := odd_sum (S:=S) (fun q hq =>
    ⟨(hs q hq).1.odd_of_ne_two (ne_of_gt (hs q hq).2),(hs q hq).2⟩)
  have h : ∏ q ∈ S, (1+w q) ≤ 2 := by
    calc
      _ ≤ ∏ q ∈ S, exp (w q) := prod_le_prod₀
        (fun q _ => add_nonneg zero_le_one (w_nn q)) (fun q _ => by rw [add_comm];apply add_one_le_exp)
      _ = exp (∑ q ∈ S, w q) := (exp_sum ..).symm
      _ ≤ exp (log 2) := exp_le_exp.mpr le
      _ = _ := exp_log (by norm_num)
  unfold over
  linarith

theorem over_insert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    over (insert q S) = over S + w q * (1 + over S) := by
  unfold over
  rw [prod_insert hq]
  ring

theorem at_limit {T P : ℕ} (hp : 0 < T) (le : T ≤ P) :
    2 / (P:ℝ)^2 ≤ charge T P := by
  have a : 0 < (T:ℝ) := by exact_mod_cast hp
  have b : (T:ℝ) ≤ P := by exact_mod_cast le
  have c := a.trans_le b
  have eq : (P:ℝ)^2 = (P:ℝ)*√(P:ℝ)*√(P:ℝ) := by rw [mul_assoc,mul_self_sqrt c.le,pow_two]
  rw [eq,charge,w]
  calc
    _ = 2/√(P:ℝ) * (1/((P:ℝ)*√(P:ℝ))) := by ring
    _ ≤ _ := by gcongr

end
end ShiftGap.Branch
