import Rigidity.LowerOrderFinal

/-! A split in the subtree contracts the residual loss at each
strict ancestor by 2/5. This is a direct Bellman proof. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryCone (L : SplitRows k) (p : Prices k) :=
  (∀ i, 0 < p i) ∧ ∀ i j, splitAncestor L i j → (5/2) * p i ≤ p j

theorem memoryCone.lower (hp : memoryCone L p) : lowerCone L p :=
  ⟨hp.1,fun i j h => by linarith [hp.1 i,hp.2 i j h]⟩

theorem memoryCone.exchL (hp : memoryCone L p) (v : Slot k) :
    0 ≤ Rigidity.exchL L p v ∧ Rigidity.exchL L p v ≤ (2/5)*p v * log 2 := by
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold Rigidity.exchL
  constructor
  · exact sum_nonneg (fun i _ => ite_nonneg (mul_nonneg (hp.1 i).le hl) le_rfl)
  by_cases h : ∃ i, directSplit L i v
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i,ite_eq_left hi]
    · exact mul_le_mul_of_nonneg_right (by linarith [hp.2 _ _ hi.1]) hl
    · intro j _ hj; exact ite_eq_right fun h => hj (h.unique hi)
    simp
  push Not at h
  simp only [h,↓reduceIte,sum_const_zero]
  exact mul_nonneg (by have := hp.1 v; positivity) hl

theorem memory_log_bound {a t : ℝ} (ha : a ≤ (2/5)*log 2) (ht : 0 ≤ t) :
    log (2 + exp a) ≤ (2/5)*t + log (2 + exp (a-t)) := by
  have h : exp a ≤ 4/3 := by
    apply (le_log_iff_exp_le (by norm_num : (0:ℝ) < 4/3)).mp
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  rw [←log_exp ((2/5)*t),←log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [mul_add,← exp_add,show 2/5*t+(a-t) = a + (-(3/5)*t) by ring,exp_add]
  linarith only [add_one_le_exp (2/5*t),mul_le_mul_of_nonneg_right h ht,
    mul_le_mul_of_nonneg_left (add_one_le_exp (-(3/5)*t)) (exp_pos a).le]

theorem memory_G_contract {r l x y : ℝ} (hr : 0 < r) (hl : l ≤ (2/5)*r * log 2)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    exchG r l y - exchG r l x ≤ (2/5)*(y-x) := by
  have h := memory_log_bound (a := (l-x)/r) (t := (y-x)/r)
    ((div_le_iff₀ hr).mpr (by linarith)) (div_nonneg (sub_nonneg.mpr hy) hr.le)
  rw [←sub_div,show l - x - (y - x) = l-y by ring] at h
  unfold exchG pressD
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_add,←mul_assoc,mul_comm r (2/5),mul_assoc,mul_div_cancel₀ _ hr.ne'] at h'
  linarith

theorem memory_G_init {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) :
    exchG r l 0 ≤ (29/100)*r := by
  have h := one_le_exp (div_nonneg (show (0:ℝ) ≤ l-0 by linarith) hr.le)
  have h' := log_le_log (by norm_num : (0:ℝ)<3)
    (by linarith : 3 ≤ 2 + exp ((l-0)/r))
  rw [exchG,mul_comm (29/100)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold pressD
  linarith [Real.log_two_lt_d9,Real.log_three_gt_d9]

theorem memory_update (hp : memoryCone L p) (hc : 0 ≤ c) (hi : splitAncestor L i v) :
    exchUpdate L p v c i ≤ (2/5)*c i := by
  have hm := exchAnc_mem.mpr hi
  simp only [exchUpdate,exchRun,exchNext,hm,↓reduceIte]
  have h : exchSeg (exchAnc L v) i.val (i.val+1) = {i} := by
    ext j
    rw [exchSeg_mem,mem_singleton]
    constructor
    · intro e; exact Fin.ext (by omega)
    rintro rfl
    exact ⟨hm,le_rfl,Nat.lt_succ_self _⟩
  rw [exchCost_add (Nat.le_succ _) (exchSlot i),exchCost.eq_def c _ i.val,h,sum_singleton]
  exact (memory_G_contract (hp.1 v) (hp.exchL v).2
    (exchCost_nonneg hc) (le_add_of_nonneg_left (hc i))).trans_eq (by ring)

end
end Rigidity
