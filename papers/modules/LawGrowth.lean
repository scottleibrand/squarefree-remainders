import LawReserve

/-! When the number of residues grows like a power of log X,
the product of the local costs still fits in a single slack power. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Filter
variable {β γ D : ℝ}

lemma sublinear (D : ℝ) (lt : γ < 1) :
    ∀ᶠ j : ℕ in atTop, exp (D*(j:ℝ)^γ) ≤ (2:ℝ)^j := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := (tendsto_rpow_atTop (sub_pos.mpr lt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (D/log 2)),eventually_gt_atTop 0] with j dj jp
  have x : D ≤ (j:ℝ)^(1-γ)*log 2 := (div_le_iff₀ lp).mp dj
  have u : D*(j:ℝ)^γ ≤ (j:ℝ)*log 2 := by
    apply (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (j:ℝ)^γ)).trans_eq
    rw [mul_right_comm,← rpow_add (by positivity),sub_add_cancel,rpow_one]
  exact (exp_le_exp.mpr u).trans_eq (by rw [exp_nat_mul,exp_log (by norm_num)])

theorem grow (lo : 1/2 ≤ β) (hi : β ≤ 1) (lt : 1 < α*β)
    (g : γ*β < 1) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Finset ℕ) (f : Masks),
      (∀ p ∈ P, ((f p).card:ℝ) ≤ D*(j:ℝ)^γ) → reserve f P α ≤ (2:ℝ)^j := by
  let K := 2*(2*D)^β*cost (α*β)
  filter_upwards [sublinear K g] with j big
  intro P f size
  apply (reserve_bound lo hi lt (by positivity) size).trans
  apply le_trans _ big
  apply le_of_eq
  congr 1
  rw [← mul_assoc 2,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)]
  unfold K
  ring

def slack (k : ℕ) := 1/(4*((423*k:ℕ):ℝ))
def slope (k : ℕ) := 1+4*slack k
def growth (k : ℕ) := 1+slack k

lemma slack_bounds (kp : 1 ≤ k) : 0 < slack k ∧ slack k < 1/4 := by
  have t : 1 < ((423*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 423*k)
  refine ⟨by unfold slack;positivity,?_⟩
  unfold slack
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem sized (kp : 1 ≤ k) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Finset ℕ) (f : Masks),
      (∀ p ∈ P, ((f p).card:ℝ) ≤ D*(j:ℝ)^growth k) → reserve f P (slope k) ≤ (2:ℝ)^j := by
  obtain ⟨a,b⟩ := slack_bounds kp
  apply grow (β:=1-2*slack k) (by linarith) (by linarith) _ _ dp
  · unfold slope
    nlinarith
  unfold growth
  nlinarith

end
end PairBound.Law
