import Hooley

/-! A finite comparison that works even far below the local limit scale. -/
noncomputable section
open Filter Topology Finset DeltaLimit CenterWindow
namespace Shrink

theorem wider (n : ℕ) {h w : ℝ} (hw : h ≤ w) : delta n h ≤ delta n w := by
  apply ciSup_le
  intro a
  refine le_trans ?_ (DeltaOrder.count_le n w a)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hd,hl,hr⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hd,hl,hr.trans (by linarith)⟩

theorem split (n : ℕ) (v w : ℝ) : delta n (v+w) ≤ delta n v + delta n w := by
  apply ciSup_le
  intro a
  refine le_trans ?_ (add_le_add (DeltaOrder.count_le n v a)
    (DeltaOrder.count_le n w (a+v)))
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hd,hl,hr⟩ := mem_filter.mp hi
  rcases le_or_gt (Real.log i) (a+v) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hd,hl,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hd,h,by linarith⟩)

theorem copies (n : ℕ) (w : ℝ) (k : ℕ) : delta n (k*w) ≤ k * delta n w := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    apply ciSup_le
    intro a
    simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (split _ _ _).trans (add_le_add ih le_rfl)

def mass (x w : ℝ) := squareSum w x / (x * Real.log x)
def ratio (x w : ℝ) := mass x w / w^2

theorem compare {x v w : ℝ} (hx : 1 < x) (hv : 0 < v) (hw : 0 < w) :
    ratio x v ≤ (1+w/v)^2 * ratio x w := by
  have hp := Real.log_pos hx
  have xp := zero_lt_one.trans hx
  let k := ⌈v/w⌉₊
  have cover : v ≤ k*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hk : (k:ℝ) ≤ v/w+1 := (Nat.ceil_lt_add_one (div_nonneg hv.le hw.le)).le
  have bound : squareSum v x ≤ (v/w+1)^2 * squareSum w x := by
    unfold squareSum
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (delta_nn _ _) ((wider n cover).trans
      ((copies n w k).trans (mul_le_mul_of_nonneg_right hk (delta_nn _ _)))) _
  unfold ratio mass
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right bound
    (by positivity : 0 ≤ x * Real.log x)) (sq_nonneg v)).trans_eq ?_
  field_simp

theorem floor_limit {c : ℝ} (hc : HasConstant c) {w : ℝ → ℝ}
    (pos : ∀ᶠ x in atTop, 0 < w x) (small : Tendsto w atTop (𝓝 0)) :
    ∀ b < c, ∀ᶠ x in atTop, b < ratio x (w x) := by
  have a : Tendsto (fun x => ratio x 1) atTop (𝓝 c) := by
    simpa [ratio,mass] using hc 1 one_pos
  have t : Tendsto (fun x => ratio x 1 / (1+w x/1)^2) atTop (𝓝 c) := by
    simpa [Pi.div_def] using a.div (((small.div_const 1).const_add 1).pow 2) (by norm_num)
  intro b hb
  filter_upwards [t.eventually (lt_mem_nhds hb),pos,eventually_gt_atTop 1] with x h p hx
  exact lt_of_lt_of_le h ((div_le_iff₀' (by positivity : 0 < (1+w x/1)^2)).mpr
    (compare hx one_pos p))

#print axioms compare
#print axioms floor_limit
end Shrink

namespace Shrink
theorem lower :
    ∃ c : ℝ, 3 / (Real.pi ^ 2 * (3/2 - Real.log 2)) ≤ c ∧
      HasConstant c ∧ ∀ w : ℝ → ℝ, (∀ᶠ x in atTop, 0 < w x) →
        Tendsto w atTop (𝓝 0) → ∀ b < c, ∀ᶠ x in atTop, b < ratio x (w x) := by
  obtain ⟨c,lb,_,hc⟩ := Hooley.second_moment
  exact ⟨c,lb,hc,fun _ => floor_limit hc⟩
#print axioms lower
end Shrink
