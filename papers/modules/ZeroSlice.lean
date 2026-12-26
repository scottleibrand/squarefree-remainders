import ZeroTop

/-! Each binary slice loses at most one boundary input and one incomplete period. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open DyadicEdge (root root_inj)
open ZeroStatement (earlyModel lateModel)
variable {w d b L u : ℕ}

def frequency (B L d b : ℕ) := avg (modulus B) (upper B L d b)
def bottom (B r : ℕ) := avg (modulus B) (silent B r)

lemma early_eq (cy : cycle B T) (r : ℕ) : earlyModel B T r = bottom B r := by
  rw [earlyModel,same,bottom]
  have f (x : ℕ) : (page B (r*T) r x).Nonempty ↔ ∃ s ∈ layer (r*T) r, test B x s := by
    exact filter_nonempty_iff
  refine congrArg (avg (modulus B)) (funext fun x => ?_)
  rw [silent,compressed cy,f]
  rfl

lemma late_eq (B T r : ℕ) : lateModel B T r =
    avg (2^((r+1)*T)) (frequency B ((r+1)*T) (r+1)) := by
  unfold lateModel frequency upper
  have swap (x b : ℕ) (s : Finset ℕ) : (test B x s ∧ b < value s) ↔ b < value s ∧ test B x s := and_comm
  simp only [same,page,mem_filter,and_assoc,swap]
  rfl

lemma early_cost (cy : cycle B T) (fit : r*T ≤ h) :
    |block h (blank B h r) - earlyModel B T r| ≤ (modulus B:ℝ)/2^h := by
  have e : block h (blank B h r) = block h (silent B r) :=
    congrArg (fun a : ℝ => a / 2^h) (sum_congr rfl
      (fun _ hi => early_formula cy fit (mem_range.mp hi)))
  rw [e,early_eq cy]
  refine charge (u:=id) (g:=silent B r) B h (fun _ => unit _) ?_ (fun _ _ eq => eq)
  intro x
  rw [silent,silent,poss_eq r (Nat.mod_modEq x (modulus B))]

lemma regular (B L d b w u : ℕ) :
    |(∑ j ∈ range (2^w), upper B L d b (root B w (u+j))) -
      (2:ℝ)^w * frequency B L d b| ≤ modulus B := by
  have p := modulus_pos B
  have z := DyadicEdge.in_avg (g:=upper B L d b) p (fun _ _ => unit _)
  rw [← show ((2^w:ℕ):ℝ) = 2^w by push_cast;rfl]
  refine DyadicEdge.partial_sum p z.1 z.2 (fun _ _ => unit _) ?_
  intro a _
  rw [frequency,avg,mul_div_cancel₀ _ (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr p.ne')]
  simp only [← Nat.add_assoc]
  exact DyadicEdge.permute (u:=fun j => root B w (u+a+j)) p
    (fun _ hi _ hj => root_inj B w _ hi hj)
    (fun _ _ => upper_mod L d b (Nat.mod_modEq _ _).symm)

lemma slice_cost (cy : cycle B T) (e : h = w+d*T) (size : k+d = h+1)
    (lt : b < 2^(d*T)) :
    |(∑ j ∈ range (2^w), blank B h k (input h (b*2^w+j))) -
      (2:ℝ)^w * frequency B (d*T) d b| ≤ 1 + modulus B := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (regular B (d*T) d b w (b*2^w)))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (pow_pos (by decide : (0:ℕ) < 2) _)) ?_]
  · rw [abs_le]
    exact ⟨neg_le_sub_iff_le_add.mpr (by
      exact (flag_le_one _).trans (le_add_of_nonneg_left (nn _))),
      sub_le_self _ (nn _) |>.trans (flag_le_one _)⟩
  intro j hj ne
  rw [upper_formula cy e size lt (Nat.pos_of_ne_zero ne) (mem_range.mp hj),sub_self,abs_zero]

#print axioms early_cost
#print axioms slice_cost

end
end NoHit
