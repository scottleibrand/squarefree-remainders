import PriceTree

/-! For exponents above the comparison error, a power saving is equivalent to exponential decay of fixed-run probabilities. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open PairBound Law.Far


def size (L : ℕ) (β : ℝ) : ℝ := ((2:ℝ)^L)^β
def decay (δ : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, α L ≤ C/size L δ
def localBound (β : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, (exceptions L (2^(L+1)):ℝ) ≤ C*size L β

lemma size_pos (L : ℕ) (β : ℝ) : 0 < size L β := by unfold size;positivity

lemma size_mono (L : ℕ) (h : ε ≤ β) : size L ε ≤ size L β :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) h

lemma size_succ (L : ℕ) (β : ℝ) : size (L+1) β = (2:ℝ)^β*size L β := by
  unfold size
  rw [pow_succ',Real.mul_rpow (by norm_num) (by positivity)]

lemma size_one (L : ℕ) (bp : 0 ≤ β) : 1 ≤ size L β := Real.one_le_rpow (one_le_pow₀ (by norm_num)) bp

lemma size_sub (L : ℕ) (β : ℝ) : size L (1-β) = (2:ℝ)^L/size L β := by
  unfold size
  rw [Real.rpow_sub (by positivity),Real.rpow_one]

lemma decrement (L : ℕ) : α (L+1) ≤ α L := by
  apply le_of_tendsto_of_tendsto (density (L+1)) (density L)
  refine Eventually.of_forall fun X => freq_mono ?_
  exact fun n _ h => ⟨h.1,fun i hi => h.2 i (by omega)⟩

lemma transfer (h : 28/43 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      |(exceptions L (2^(L+1)):ℝ) - (2:ℝ)^L*mean L| ≤ C*size L β := by
  obtain ⟨γ,gp,ok⟩ := Law.Far.uniform (sub_pos.mpr h)
  rw [add_sub_cancel] at ok
  obtain ⟨C,cp,hc⟩ := combined gp ok
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C*(2:ℝ)^β,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop 2] with L lx lp
  have u : (2:ℕ)^(L+1) = 2^L+2^L := by rw [pow_succ',two_mul]
  have px : X ≤ 2^(L+1) := by have v : L < (2:ℕ)^L := Nat.lt_two_pow_self;omega
  have b := hX _ px L lp (by omega) le_rfl
  rw [show (2:ℕ)^(L+1)-2^L=2^L by omega,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at b
  change |_ - _| ≤ C*size (L+1) β at b
  rwa [size_succ,← mul_assoc] at b

theorem local_iff (h : 28/43 < β) : localBound β ↔ decay (1-β) := by
  obtain ⟨K,kp,cmp⟩ := transfer h
  constructor
  · rintro ⟨C,cp,cl⟩
    refine ⟨2*(C+K),by positivity,?_⟩
    filter_upwards [cl,cmp] with L c w
    have a := (abs_le.mp w).1
    have b := mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) L) (Early.positive (L+1)).le
    have sp := size_pos L β
    rw [size_sub,div_div_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold mean at a
    linarith
  rintro ⟨C,cp,cl⟩
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [cl,cmp] with L c w
  have a := (abs_le.mp w).2
  have b := mul_le_mul_of_nonneg_left (decrement L) (by positivity : (0:ℝ) ≤ 2^L)
  have sp := size_pos L β
  rw [size_sub,div_div_eq_mul_div,le_div_iff₀ (by positivity)] at c
  unfold mean at a
  linarith

end
end ShiftGap.Price
