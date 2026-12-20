import SpaceRows

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A surjection of a finite type to itself is a permutation. -/
def permanent (A : I → I → ℂ) : ℂ :=
  ∑ f : I → I, if Function.Surjective f then ∏ i, A i (f i) else 0

lemma missing (f : I → I) :
    ∑ T ∈ (univ : Finset I).powerset,
      (if ∀ i, f i ∉ T then (-1 : ℂ)^T.card else 0) =
      if Function.Surjective f then (1 : ℂ) else 0 := by
  let S := univ.filter fun j => ∀ i, f i ≠ j
  have he : (univ : Finset I).powerset.filter (fun T => ∀ i, f i ∉ T) = S.powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    constructor
    · intro h j hj
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => h i (hi.symm ▸ hj)⟩
    · intro h i hi
      exact (mem_filter.mp (h hi)).2 i rfl
  rw [← sum_filter, he]
  have h := prod_one_add (f := fun _ : I => (-1 : ℂ)) S
  simp only [prod_const, add_neg_cancel] at h
  rw [← h]
  by_cases hf : Function.Surjective f
  · have hem : S = ∅ := by
      ext j
      obtain ⟨i, hi⟩ := hf j
      simp [S, show ¬∀ k, f k ≠ j from fun h => h i hi]
    simp [hem, hf]
  · have hne : S.Nonempty := by
      unfold Function.Surjective at hf
      push Not at hf
      obtain ⟨j,hj⟩ := hf
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    simp [hf, zero_pow (card_pos.mpr hne).ne']

theorem ryser (A : I → I → ℂ) :
    permanent A = ∑ T ∈ (univ : Finset I).powerset, (-1 : ℂ)^T.card *
      ∏ i, ∑ j ∈ Tᶜ, A i j := by
  have h (T : Finset I) (i : I) : ∑ j ∈ Tᶜ, A i j = ∑ j, if j ∉ T then A i j else 0 := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  simp_rw [h, Fintype.prod_sum, mul_sum, prod_ite_zero]
  rw [sum_comm]
  unfold permanent
  refine sum_congr rfl fun f _ => ?_
  simp only [mem_univ, forall_const]
  have h' := congrArg (fun x : ℂ => x * ∏ i, A i (f i)) (missing f)
  simp only [sum_mul, ite_mul, zero_mul, one_mul] at h'
  simpa only [mul_ite, mul_zero] using h'.symm

/-- Correlation bound for a permutation average before division by the factorial. -/
theorem permanent_bound (G : Finset I) (A : I → I → ℂ) {B R : ℝ}
    (hg : 0 < G.card) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (ha : ∀ i j, ‖A i j‖ ≤ 1)
    (hc : ∀ i ∈ G, ∀ k ∈ G, ‖∑ j, A i j * conj (A k j)‖ ≤
      (if i = k then (Fintype.card I : ℝ) else 0) + B)
    (he : (Fintype.card I : ℝ) * (Fintype.card I + (G.card : ℝ) * B) ≤ R^2 * G.card) :
    ‖permanent A‖ ≤ (2 : ℝ)^Fintype.card I *
        (R^G.card * (Fintype.card I : ℝ)^Gᶜ.card) := by
  rw [ryser]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _T ∈ (univ : Finset I).powerset,
          (R^G.card * (Fintype.card I : ℝ)^Gᶜ.card) := by
      refine sum_le_sum fun T _ => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact columnProduct G Tᶜ A hg hb hr ha hc he
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset, card_univ]; push_cast; rfl

#print axioms permanent_bound

end
end RunSpacing
