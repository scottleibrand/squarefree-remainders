import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import StefLower

namespace StefWalk
open Real Finset Filter Topology
noncomputable section
def mass (b : ℝ) (k : ℕ) := exp (-b)*b^k/(k.factorial:ℝ)
def step (b d : ℝ) (k : ℕ) := d*((k:ℝ)-b)
def cumul (b d t : ℝ) := b*(exp (t*d)-1-t*d)
def survival (b d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, h => ∑' k : ℕ, mass b k * (if step b d k ≤ h then
      survival b d n (h-step b d k) else 0)

theorem law (b : ℝ) : HasSum (mass b) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp b).mul_left (exp (-b)) using 1
  · ext k; simp [mass,mul_div_assoc]
  · simp [← exp_eq_exp_ℝ,← exp_add]

theorem mgf (b d t h : ℝ) :
    HasSum (fun k => mass b k * exp (t*(step b d k-h-6)))
      (exp (cumul b d t-t*(h+6))) := by
  let r := b*exp (t*d)
  convert (law r).mul_left (exp (cumul b d t-t*(h+6))) using 1
  · ext k
    unfold mass r step cumul
    rw [mul_pow, ← exp_nat_mul]
    field_simp
    rw [mul_comm (exp (-b)),mul_assoc (b^k),← exp_add,mul_assoc (b^k),mul_assoc (b^k),← exp_add,← exp_add]
    ring_nf
  · simp

theorem bounds {b : ℝ} (hb : 0 ≤ b) (d : ℝ) (n : ℕ) (h : ℝ) :
    0 ≤ survival b d n h ∧ survival b d n h ≤ 1 := by
  induction n generalizing h with
  | zero => simp [survival]
  | succ n ih =>
    rw [survival]
    let f := fun k => mass b k * (if step b d k ≤ h then survival b d n (h-step b d k) else 0)
    have c (k) : 0 ≤ f k ∧ f k ≤ mass b k := by
      have hp : 0 ≤ mass b k := by unfold mass; positivity
      unfold f
      split
      · exact ⟨mul_nonneg hp (ih _).1,mul_le_of_le_one_right hp (ih _).2⟩
      · simp [hp]
    have s : Summable f := Summable.of_nonneg_of_le (fun k => (c k).1)
      (fun k => (c k).2) (law b).summable
    exact ⟨tsum_nonneg (fun k => (c k).1),
      (s.tsum_le_tsum (fun k => (c k).2) (law b).summable).trans_eq (law b).tsum_eq⟩

def paid (b d t h : ℝ) (k : ℕ) := mass b k * exp (t*(step b d k-h-6))
def credit (b d t h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if h < step b d k then 4*t*paid b d t h k else 0

theorem shift {b d t h : ℝ} (k : ℕ) :
    ((k+1:ℕ):ℝ)*paid b d t h (k+1) = b*exp (t*d)*paid b d t h k := by
  unfold paid mass
  rw [← mul_assoc,StefLower.shiftMass]
  have e : t*(step b d (k+1)-h-6) = t*d + t*(step b d k-h-6) := by
    unfold step; push_cast;ring
  rw [e,exp_add];ring

theorem payExit {b d t h : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : |d| ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hh : 0 ≤ h)
    (k : ℕ) (hit : h < step b d k) :
    paid b d t h k - mass b k ≤ credit b d t h k - credit b d t h (k+1) := by
  have p (i) : 0 ≤ paid b d t h i := by unfold paid mass; positivity
  have cost : paid b d t h k - mass b k ≤ t*(step b d k-h-6)*paid b d t h k := by
    have aux := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t*(step b d k-h-6)))) (p k)
    rw [add_mul,one_mul] at aux
    have eq : exp (-(t*(step b d k-h-6)))*paid b d t h k = mass b k := by
      unfold paid;rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]
    rw [eq] at aux
    linarith
  rw [credit]; simp only [hit,↓reduceIte]
  apply cost.trans
  obtain ⟨dl,du⟩ := abs_le.mp hd
  have z : 0 ≤ t*paid b d t h k := mul_nonneg ht (p _)
  cases k with
  | zero =>
    have le : step b d 0 ≤ 2 := by unfold step; push_cast;nlinarith
    rw [credit]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show step b d 0-h-2 ≤ 0 by linarith) z]
  | succ k =>
    rw [credit]
    have dif : step b d (k+1) = step b d k + d := by unfold step;push_cast;ring
    split
    next prev =>
      have e : exp (t*d) ≤ 2 := by
        have td : t*d ≤ 1/2 := by nlinarith
        apply (exp_le_exp.mpr td).trans
        exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
      have rate : b*exp (t*d) ≤ 2 := by nlinarith [exp_pos (t*d)]
      have a := (shift (b:=b) (t:=t) (d:=d) (h:=h) k).le.trans
        (mul_le_mul_of_nonneg_right rate (p k))
      have le : step b d (k+1)-h-2 ≤ 2*((k+1:ℕ):ℝ) := by
        unfold step;push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr du) (show 0 ≤ (k:ℝ)+1-b by linarith [Nat.cast_nonneg (α:=ℝ) k])]
      linarith only [mul_le_mul_of_nonneg_right le z,mul_le_mul_of_nonneg_left a ht]
    next prev =>
      linarith only [mul_nonpos_of_nonpos_of_nonneg
        (show step b d (k+1)-h-2 ≤ 0 by linarith) z]
end
end StefWalk
#print axioms StefWalk.law
#print axioms StefWalk.mgf
#print axioms StefWalk.bounds
#print axioms StefWalk.payExit
