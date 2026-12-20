import SpaceMass

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Off the central arc only a small amount of the geometric kernel remains. -/
lemma away {x : ℂ} {H : ℕ} (hx : ‖x‖ = 1)
    (ha : 16 ≤ (H : ℝ) * ‖x - 1‖^2) :
    ‖∑ j : Fin H, x ^ (j : ℕ)‖^2 ≤ (H : ℝ) / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j)]
  let S := ∑ j ∈ range H, x ^ j
  have h : ‖S‖ * ‖x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, hx, one_pow, norm_one]; norm_num)
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hsq
  have h' := mul_le_mul_of_nonneg_left ha (sq_nonneg ‖S‖)
  have h'' := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) H)
  change ‖S‖^2 ≤ _
  linarith only [h', h'']

lemma unit_cancel {x : ℂ} (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj', hx, Complex.ofReal_one, one_pow]

lemma orthog {D : ℕ} {v w : ℂ} (hv : v^D = 1) (hw : w^D = 1)
    (hn : ‖w‖ = 1) (hne : v ≠ w) :
    ∑ z : Fin D, (v * conj w) ^ (z : ℕ) = 0 := by
  have h : v * conj w ≠ 1 := by
    intro hh
    apply hne
    calc
      v = v * (w * conj w) := by rw [unit_cancel hn, mul_one]
      _ = w * (v * conj w) := by ring
      _ = w := by rw [hh, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun z => (v * conj w)^z), geom_sum_eq h, mul_pow,
    hv, ← map_pow, hw, map_one, one_mul, sub_self, zero_div]

/-- Exact total squared mass. The frequency characters must be distinct. -/
lemma full {D : ℕ} (v c : I → ℂ)
    (hv : ∀ i, v i ^ D = 1) (hn : ∀ i, ‖v i‖ = 1)
    (hu : ∀ i, ‖c i‖ = 1) (hi : Function.Injective v) :
    ∑ z : Fin D, ‖∑ i, c i * (v i)^(z : ℕ)‖^2 =
      (D : ℝ) * Fintype.card I := by
  let A := fun i (z : Fin D) => c i * v i ^ (z : ℕ)
  have hz (z : Fin D) : ‖∑ i, A i z‖^2 =
      ((∑ i, A i z) * conj (∑ i, A i z)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have he (i j : I) : ∑ z, (A i z * conj (A j z)).re =
      if i = j then (D : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      simp only [Complex.mul_conj', A, norm_mul, norm_pow, hu, hn, one_pow, mul_one]
      simp
    · simp only [h, ↓reduceIte]
      have hterm (z : Fin D) : A i z * conj (A j z) =
          c i * conj (c j) * ((v i * conj (v j)) ^ (z : ℕ)) := by
        simp only [A, map_mul, map_pow, mul_pow]
        ring
      simp_rw [hterm]
      rw [← Complex.re_sum, ← mul_sum, orthog (hv i) (hv j) (hn j) (hi.ne h),
        mul_zero, Complex.zero_re]
  change ∑ z, ‖∑ i, A i z‖^2 = _
  simp only [hz, map_sum, sum_mul_sum, Complex.re_sum]
  rw [sum_comm]
  have hs (i : I) : (∑ z, ∑ j, (A i z * conj (A j z)).re) = (D : ℝ) := by
    rw [sum_comm]
    simp only [he]
    simp
  simp_rw [hs]
  simp [mul_comm]

omit [DecidableEq I] in
/-- Finite spacing estimate. Each point x a lies on the unit circle.
S consists of negated centres. P indexes points inside the target arc. -/
theorem spacing {D H : ℕ} (S : Finset (Fin D)) (P : Finset I)
    (x : I → ℂ) (u : ℂ) (C : ℝ) (hp : 0 < H) (hc : 0 ≤ C)
    (hx : ∀ a, ‖x a‖ = 1) (hu : ‖u‖ = 1) (hd : u ^ D = 1)
    (hi : Function.Injective (fun j : Fin H => u ^ (j : ℕ)))
    (he : H * C ≤ (Fintype.card I : ℝ) / 2)
    (hf : ∀ i j : Fin H, i ≠ j →
      ‖∑ a, x a ^ (i : ℕ) * conj (x a ^ (j : ℕ))‖ ≤ C)
    (ha : ∀ a, a ∉ P → ∀ z ∈ S, 16 ≤ (H : ℝ) * ‖x a * u ^ (z : ℕ) - 1‖^2) :
    S.card * (Fintype.card I : ℝ) ≤ 4 * D * P.card := by
  let A := fun (z : ↥S) a (j : Fin H) => (x a * u ^ (z.val : ℕ)) ^ (j : ℕ)
  have hunit (z : ↥S) (a : I) : ‖x a * u ^ (z.val : ℕ)‖ = 1 := by
    rw [norm_mul, norm_pow, hx, hu, one_pow, mul_one]
  have hgoal : (Fintype.card (↥S) : ℝ) * Fintype.card I ≤ 4 * (D : ℝ) * P.card := by
    apply mass A P C D (by simpa using hp) hc (by simpa using he)
    · intro z a j
      unfold A
      rw [norm_pow, hunit, one_pow]
    · intro z i j hij
      let w := u ^ (z.val : ℕ)
      have hw : ‖w‖ = 1 := by simp [w, hu]
      have ht (a : I) : A z a i * conj (A z a j) =
          (w ^ (i : ℕ) * conj (w ^ (j : ℕ))) *
          (x a ^ (i : ℕ) * conj (x a ^ (j : ℕ))) := by
        simp only [A, w, mul_pow, map_mul]
        ring
      simp_rw [ht]
      rw [← mul_sum]
      simp only [norm_mul, Complex.norm_conj, norm_pow, hw, one_pow, one_mul]
      exact hf i j hij
    · intro a
      let f := fun z : Fin D => ‖∑ j : Fin H, (x a * u ^ (z : ℕ)) ^ (j : ℕ)‖^2
      have htot : ∑ z, f z = (D : ℝ) * Fintype.card (Fin H) := by
        have hv (i : Fin H) : (u ^ (i : ℕ)) ^ D = 1 := by
          rw [pow_right_comm, hd, one_pow]
        have h := full (fun i : Fin H => u ^ (i : ℕ)) (fun i => x a ^ (i : ℕ))
          hv (by simp [norm_pow, hu]) (by simp [norm_pow, hx]) hi
        unfold f
        refine Eq.trans ?_ h
        refine sum_congr rfl fun z _ => ?_
        congr 2
        refine sum_congr rfl fun j _ => ?_
        rw [mul_pow, pow_right_comm u]
      change ∑ z : ↥S, f z.val ≤ _
      rw [← htot]
      have ht : (∑ z : ↥S, f z.val) = ∑ z ∈ S, f z := by
        simpa using sum_attach S f
      rw [ht]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => show 0 ≤ f a from sq_nonneg _)
    · intro a hna z
      rw [Fintype.card_fin]
      exact away (hunit z a) (ha a hna z.val z.property)
  simpa using hgoal

#print axioms spacing

end
end RunSpacing
