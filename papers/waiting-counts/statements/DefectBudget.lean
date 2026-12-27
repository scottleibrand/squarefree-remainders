import DefectContact

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

/-- No grid with all its per-point charges small enough can be larger
than the degree of the exceptional polynomial. -/
theorem shared (v : HeightInput) {k : ℕ} (kp : 0 < k) {ε : ℝ} (ep : 0 < ε) :
    ∃ D : ℕ, ∀ (S T : Finset ℕ) (a b : ℕ → ℕ),
      (∀ i ∈ T, Valid (a i) (b i)) →
      Set.InjOn (fun i => point (a i) (b i)) ↑T →
      (∀ i ∈ T, weight S <
        k*((1-ε)*height (a i) (b i) - weight (support (a i) (b i) \ S))) →
      T.card ≤ D := by
  obtain ⟨P,hP,ok⟩ := v k kp ε ep
  refine ⟨P.totalDegree,?_⟩
  intro S T a b good inj large
  by_contra! lt
  let U := T.image (fun i => point (a i) (b i))
  have big : P.totalDegree < U.card := by rwa [show U.card = _ from card_image_of_injOn inj]
  obtain ⟨x,hx,avoid⟩ := escape hP big
  choose j hj eq using fun i => mem_image.mp (hx i)
  let f (i : Fin k) := support (a (j i)) (b (j i))
  have g := ok (a ∘ j) (b ∘ j) (fun i => good _ (hj i)) (by
    change MvPolynomial.eval (fun i => point (a (j i)) (b (j i))) P ≠ 0
    rwa [show (fun i => point (a (j i)) (b (j i))) = x from funext eq])
  have tt := g.trans (outside univ f S)
  simp only [Function.comp_apply] at tt
  have : NeZero k := ⟨kp.ne'⟩
  have l : (∑ _ : Fin k, weight S) <
      ∑ i : Fin k, (k:ℝ)*((1-ε)*height (a (j i)) (b (j i)) - weight (f i \ S)) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => large _ (hj i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,sum_sub_distrib,
    ←mul_sum] at l
  have z := lt_of_mul_lt_mul_left l (Nat.cast_nonneg k)
  linarith only [tt,z]

lemma uniform (v : HeightInput) {B δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (H : ℝ) (S T : Finset ℕ) (a b : ℕ → ℕ), 0 < H → weight S ≤ B*H →
      (∀ i ∈ T, Valid (a i) (b i)) →
      Set.InjOn (fun i => point (a i) (b i)) ↑T →
      (∀ i ∈ T, H ≤ height (a i) (b i)) →
      (∀ i ∈ T, weight (support (a i) (b i) \ S) ≤ (1-δ)*height (a i) (b i)) →
      T.card ≤ D := by
  obtain ⟨r,g⟩ := exists_nat_gt (B/(δ/2))
  let k := r+1
  have m : B < k*(δ/2) := by
    have := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp g
    unfold k;push_cast;linarith
  obtain ⟨D,h⟩ := shared v (by unfold k;omega : 0 < k) (by positivity : 0 < δ/2)
  refine ⟨D,?_⟩
  intro H S T a b hp price good inj tall small
  refine h S T a b good inj ?_
  intro i hi
  refine price.trans_lt ((mul_lt_mul_of_pos_right m hp).trans_le ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (tall i hi) dp.le,small i hi]

#print axioms shared
#print axioms uniform
end
end Defect
