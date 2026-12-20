import PairTree

/-! Uniform cost of the stopped tree on one block. -/
namespace ShiftGap.Rankin
open Finset Real PairBound Filter
open scoped Classical
noncomputable section

variable {R k j : ℕ}

def tax (k : ℕ) : ℝ := 1 / ((18*k:ℕ):ℝ)

lemma price_box (k R : ℕ) (kp : 2 ≤ k) (rp : 0 < R) :
    price (R^(30*k)) (R^(6*k)) (R^(12*k)) (tax k) = 2*(R:ℝ)^(18*k+1) := by
  unfold price tax
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← pow_add,show 6*k+12*k=18*k by omega]
  have eq : (R:ℝ)^(30*k) / (R:ℝ)^(12*k) = (R:ℝ)^(18*k) := by
    rw [div_eq_iff (by positivity),← pow_add,show 18*k+12*k=30*k by omega]
  have ne : 18*k ≠ 0 := by omega
  rw [eq,one_div,Real.pow_rpow_inv_natCast (by positivity) ne,pow_succ]
  ring

def counts (k j : ℕ) (δ D : ℝ) : Prop :=
  ∀ (v : Shifts) (G : Family) (A : Finset ℕ) (L : ℕ), (∀ i < L, v i ≤ 2^j) →
    Set.InjOn v ↑(range L) → ((6*k:ℕ):ℝ) < L*(δ/2) →
    (∀ n ∈ A, Block k (2^j) n) →
    (∀ n ∈ A, demand v G L ((2^j)^(12*k)) n δ) →
    (A.card:ℝ) ≤ D*((2:ℝ)^j)^(18*k+23)

theorem window_cost (kp : 2 ≤ k) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, counts k j δ D := by
  have ep : 0 < tax k := by unfold tax;positivity
  obtain ⟨F,hf⟩ := exists_thin (by linarith : (1:ℝ) < 1+tax k)
    (by positivity : 0 < δ/2)
  let H := cost F^F.card
  have hp : 1 ≤ H := one_le_pow₀ (cost_one _)
  refine ⟨1+2*H,by linarith,?_⟩
  filter_upwards [strong k] with j s
  intro v G A L cap inj large blk req
  have bound := combined s kp ep.le dp hf cap inj large blk req
  rw [price_box _ _ kp (by positivity)] at bound
  have extra : ((2:ℝ)^j)^(18*k+1) ≤ ((2:ℝ)^j)^(18*k+23) :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  push_cast at bound
  apply bound.trans
  change _ + _ * H ≤ _
  nlinarith [mul_le_mul_of_nonneg_right extra (by linarith : 0 ≤ H)]

end
end ShiftGap.Rankin
