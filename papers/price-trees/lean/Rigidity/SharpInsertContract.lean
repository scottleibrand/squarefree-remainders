import Rigidity.SharpInsertU
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


/-- Price-monotonicity gives a factor of one half on every ancestral cost
increment. The exponential comparison proves the bound directly. -/
theorem sharp_contract {r l a b : ℝ} (hr : 0 < r) (hl : l ≤ r * log 2)
    (ha : 0 ≤ a) (hb : a ≤ b) :
    exchG r l b - exchG r l a ≤ (b-a)/2 := by
  let d := (b-a)/(2*r)
  let x := (l-a)/r
  let y := (l-b)/r
  have hd : 1 ≤ exp d := one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hb) (by positivity))
  have hx : exp x ≤ 2 := by
    have h : x ≤ log 2 := (div_le_iff₀ hr).mpr (by linarith)
    exact (exp_le_exp.mpr h).trans_eq (exp_log (by norm_num))
  have he : exp d * (exp d * exp y) = exp x := by
    rw [←exp_add,←exp_add,show d+(d+y) = x by unfold x y d; ring]
  have hh : log (2+exp x) ≤ d + log (2+exp y) := by
    rw [←exp_le_exp,exp_log (by positivity),exp_add,exp_log (by positivity)]
    apply (mul_le_mul_iff_right₀ (exp_pos d)).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hx)]
  change r * (2 * log 2 - log (2+exp y)) - r * (2 * log 2 - log (2+exp x)) ≤ _
  have ht : r*d = (b-a)/2 := by unfold d; field_simp
  linarith [mul_le_mul_of_nonneg_left hh hr.le]

theorem sharp_update_half (hp : ∀ i, 0 < p i) (hf : ∀ i j, splitAncestor L i j → p i ≤ p j)
    (hc : 0 ≤ c) (h : splitAncestor L v w) :
    exchUpdate L p w c v ≤ c v / 2 := by
  have hi := exchAnc_mem.mpr h
  have he : exchCost c (exchAnc L w) v.val (v.val+1) = c v := by
    have eq : exchSeg (exchAnc L w) v.val (v.val+1) = {v} := by
      ext i
      rw [exchSeg_mem,mem_singleton]
      constructor
      · exact fun h => Fin.ext (by omega)
      rintro rfl; exact ⟨hi,le_rfl,Nat.lt_succ_self _⟩
    rw [exchCost,eq,sum_singleton]
  rw [exchUpdate,exchRun,exchNext,ite_eq_left hi,
    exchCost_add (Nat.le_succ v.val) (exchSlot v),he]
  refine (sharp_contract (hp _) (sharp_parent_le hp hf) (exchCost_nonneg hc)
    (le_add_of_nonneg_left (hc v))).trans_eq ?_
  rw [add_sub_cancel_right]

theorem sharp_update_le (hp : ∀ i, 0 < p i) (hf : ∀ i j, splitAncestor L i j → p i ≤ p j)
    (hc : 0 ≤ c) (h : v ≠ w) : exchUpdate L p w c v ≤ c v := by
  by_cases ht : splitAncestor L v w
  · exact (sharp_update_half hp hf hc ht).trans (half_le_self (hc _))
  simp only [exchUpdate,exchRun,exchNext,exchAnc_mem,ht,h,↓reduceIte,le_refl]

theorem sharp_update_path :
    (∑ i ∈ insert w (exchAnc L w), exchUpdate L p w c i) =
      exchG (p w) (exchL L p w) (∑ i ∈ exchAnc L w, c i) := by
  rw [sum_insert exchAnc_irrefl,←exchCost_all,←exchCost_all,exchUpdate,exchRun,
    exchCost_step (Nat.zero_le k),exchCost_empty le_rfl]
  simp only [exchNext,exchAnc_irrefl,↓reduceIte]
  ring

theorem sharp_G_mono {r l m a : ℝ} (hr : 0 < r) (h : m ≤ l-a) :
    exchG r l a ≤ r * pressD (m/r) := by
  unfold pressD exchG
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log (by positivity)
    (add_le_add le_rfl (exp_le_exp.mpr (div_le_div_of_nonneg_right h hr.le)))) _) hr.le

end
end Rigidity
