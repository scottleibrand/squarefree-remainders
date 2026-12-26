import RepresentationResidues

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The finite model becomes nearly independent of the input as k grows.
No prime-by-prime independence of the powers is used. -/

lemma measure_error {M : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (h : Prob f) (dp : 0 < δ) (b : ∀ z, f z ≤ (1+δ)/(M:ℝ)) (P : ZMod M → Prop) :
    |(∑ z, f z * flag (P z))-(∑ z, flag (P z))/(M:ℝ)| ≤ δ := by
  have mp : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have a := sum_le_sum (s:=univ) fun z _ => mul_le_mul_of_nonneg_right (b z) (nn (P z))
  have c := sum_le_sum (s:=univ) fun z _ =>
    mul_le_mul_of_nonneg_right (b z) (sub_nonneg.mpr (flag_le_one (P z)))
  rw [← mul_sum,div_mul_eq_mul_div] at a
  simp_rw [mul_sub (f _),mul_one,sum_sub_distrib] at c
  rw [h.mass,← mul_sum,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one,div_mul_eq_mul_div] at c
  have v : ∑ z, flag (P z) ≤ (M:ℝ) :=
    (sum_le_sum (s:=univ) (fun z _ => flag_le_one (P z))).trans_eq
      (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one])
  have l := (le_div_iff₀ mp).mp a
  have r := (le_div_iff₀ mp).mp c
  have u := mul_le_mul_of_nonneg_left v dp.le
  have d := mul_nonneg dp.le (sum_nonneg (s:=univ) (fun z _ => nn (P z)))
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm,le_div_iff₀ mp]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ mp]
  linarith

theorem as_walk (h : cycle B T) (k n : ℕ) :
    model B T k n = ∑ z, walk (jump (modulus B) T) k z *
      flag (within (primes B) n z) := by
  have tp := h.1
  rw [model_eq,div_eq_iff (by positivity),mul_comm]
  rw [← jump_law (M:=modulus B) k T (fun x => flag (within (primes B) n x))]
  apply sum_congr rfl
  intro w _
  have dv (p) (hp : p ∈ primes B) := divides (prime_mem.mp hp).1 (prime_mem.mp hp).2
  rw [within_cast dv]
  congr 1
  apply propext
  exact ⟨fun ok p hp => ok p (prime_mem.mp hp).1.1 (prime_mem.mp hp).1.2 (prime_mem.mp hp).2,
    fun ok p pr odd le => ok p (prime_mem.mpr ⟨⟨pr,odd⟩,le⟩)⟩

theorem finite_mix (B : ℕ) (dp : 0 < δ) :
    ∃ j : ℕ, ∀ k ≥ j, ∀ n : ℕ,
      |model B (modulus B).totient k n - expected B| ≤ δ := by
  have tp := (common_cycle B).1
  have per := Nat.ModEq.pow_totient (modulus_odd B)
  obtain ⟨one,two⟩ := jumps tp per
  have h := jump_prob (modulus B) tp
  obtain ⟨j,hi⟩ := cyclic_mix h one two dp
  refine ⟨j,fun k big n => ?_⟩
  rw [as_walk (common_cycle B),← expectation B n]
  exact measure_error (h.walk k) dp (hi k big) (within (primes B) n)

end
end Representation
