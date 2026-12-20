import FarFinite

/-! Bounds on all large dyadic scales for any admissible pair of exponents. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma scales (tp : 0 < T) (gap : 3*T ≤ 2*Y) : ∀ᶠ R : ℕ in atTop, Grid T Y R := by
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop (T+1),divisor_cap (Y+T)]
    with R big cap tau
  exact ⟨tp,gap,big,cap,tau⟩

lemma setup (tp : 0 < T) (ok : 28*T ≤ 15*Y) :
    ∀ᶠ R : ℕ in atTop, Grid T Y R ∧ Method T Y R := by
  filter_upwards [scales tp (by omega : 3*T ≤ 2*Y),eventually_ge_atTop (10:ℕ).factorial,
    Triple.eventual_cap 5 (Y+T)] with R s large tau
  exact ⟨s,elementary s ok large tau⟩

lemma few {D : ℝ} (dp : 0 < D) (kp : 1 ≤ k) :
    ∀ᶠ j : ℕ in atTop, D*(j:ℝ)^growth k ≤ (2:ℝ)^j := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 2
    (by norm_num : (1:ℝ) < 2)).bound (show 0 < 1/D by positivity)
  filter_upwards [h,eventually_ge_atTop 1] with j b jp
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)^2),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^j)] at b
  have low : (1:ℝ) ≤ j := by exact_mod_cast jp
  have e : growth k ≤ ((2:ℕ):ℝ) := by
    unfold growth
    push_cast
    linarith [(slack_bounds kp).2]
  have v := Real.rpow_le_rpow_of_exponent_le low e
  rw [Real.rpow_natCast] at v
  rw [one_div,← div_eq_inv_mul] at b
  rw [mul_comm]
  exact (le_div_iff₀ dp).mp (v.trans b)

theorem dyadic {D : ℝ} (kp : 1 ≤ k) (dp : 0 < D)
    (init : ∀ᶠ R : ℕ in atTop, Grid T (423*k) R ∧ Method T (423*k) R) :
    ∀ᶠ j : ℕ in atTop, ∀ (P H : Finset ℕ) (b N : ℕ) (F : Test),
    Primes P → (H.card:ℝ) ≤ D*(j:ℝ)^growth k →
    (∀ a ∈ H, a < b) → b+N ≤ (2^j)^(423*k+T)+1 →
    N ≤ (2^j)^(423*k+T) → Bounded F 1 →
    |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤
      ((2:ℝ)^j)^(423*k+22) := by
  obtain ⟨J,ok⟩ := eventually_atTop.mp init
  filter_upwards [eventually_ge_atTop J,sized kp dp.le,few dp kp] with j bj bound card
  obtain ⟨s,meth⟩ := ok (2^j) (bj.trans (Nat.lt_two_pow_self.le))
  intro P H b N F pr size lo hi nx score
  have g := bound P (mask 1 H)
    (fun p _ => (Nat.cast_le.mpr (mask_card _ _ H)).trans size)
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow] at g ⊢
  have hc : H.card ≤ 2^j := by exact_mod_cast size.trans card
  exact finite s pr hc meth lo hi nx g score

end
end PairBound.Law.Far
