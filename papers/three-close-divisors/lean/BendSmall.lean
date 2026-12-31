import BendDistance
namespace TripleBend
open Filter Real
open scoped Topology
noncomputable section

/-- Losses that can be paid from an arbitrarily small fraction of the
logarithmic and budget allowances, simultaneously. -/
def Small (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, |f x| ≤ exp (ε*x)

namespace Small
variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Small (fun _ => c) := by
  intro ε he
  exact (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop he)).eventually
    (eventually_ge_atTop |c|)

theorem linear : Small (fun x => x) := by
  intro ε he
  have k := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  simp only [rpow_one] at k
  filter_upwards [k.eventually (gt_mem_nhds he),eventually_gt_atTop (0:ℝ)] with x h p
  rw [abs_of_pos p,←log_le_iff_le_exp p]
  exact ((div_lt_iff₀ p).mp h).le

theorem mul (a : Small f) (b : Small g) : Small (fun x => f x*g x) := by
  intro ε he
  filter_upwards [a _ (half_pos he),b _ (half_pos he)] with x u v
  rw [abs_mul]
  refine (mul_le_mul u v (abs_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [←exp_add];congr 1;ring

theorem add (a : Small f) (b : Small g) : Small (fun x => f x+g x) := by
  intro ε he
  filter_upwards [a _ (half_pos he),b _ (half_pos he),const 2 _ (half_pos he)] with x u v z
  have e : (2:ℝ) ≤ exp (ε/2*x) := (le_abs_self _).trans z
  apply (abs_add_le _ _).trans
  refine (add_le_add u v).trans ?_
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq
  rw [←exp_add];congr 1;ring

theorem pow (a : Small f) (n : ℕ) : Small (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact const 1
  | succ n ih => simp only [pow_succ];exact ih.mul a

theorem pay (a : Small f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, f (log T+M) ≤ exp (ε*log T+ε*M) := by
  obtain ⟨b,h⟩ := eventually_atTop.1 (a _ he)
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop b)] with T t
  intro M
  rw [← mul_add]
  exact (le_abs_self _).trans (h (log T+M) (t.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))

end Small
end
end TripleBend
#print axioms TripleBend.Small.pay
