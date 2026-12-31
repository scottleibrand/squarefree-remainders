import AiryFree

/-! Compare unbounded terminal tests to ordinary interval events. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE
open Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h C D H : ℝ}
  {f g w : ℝ → ℝ} {j : ℕ → Jump m α A u v M}

theorem propagated (ha : 0 < α) (hu : 0 < u) (hh : 0 < h)
    (b : Bound h 1 0 C g) (j : ℕ → Jump m α A u v M) (i n : ℕ) :
    Bound h 1 0 (C*grow A h n) (Jump.path j h g i n) := by
  induction n generalizing i with
  | zero => simpa [grow,Jump.path] using b
  | succ n ih =>
    rw [grow_step,← mul_assoc,Jump.path]
    have dp := hu.trans_le (j i).charge.1
    exact (ih (i+1)).forward (center ((j i).entry ha hu).law) m.meas (by norm_num)
      hh le_rfl (by norm_num) (by simp;positivity)

theorem path_compare (ha : 0 < α) (hu : 0 < u) (hh : 0 < h)
    (b : Bound h 1 0 C g) (nw : ∀ x, 0 ≤ w x) (e : ∀ x, 0 ≤ x → w x ≤ g x)
    (j : ℕ → Jump m α A u v M) (i n : ℕ) (x : ℝ) :
    Jump.path j h w i n x ≤ Jump.path j h g i n x ∨ n = 0 ∧ x < 0 := by
  induction n generalizing i x with
  | zero =>
    rcases le_or_gt 0 x with hx|hx
    · exact Or.inl (e x hx)
    · exact Or.inr ⟨rfl,hx⟩
  | succ n ih =>
    left
    rw [Jump.path,Jump.path,kernel,kernel]
    by_cases hx : 0 ≤ x
    · rw [cut_right hx,cut_right hx]
      have a := propagated ha hu hh b j (i+1) n
      have dp := hu.trans_le (j i).charge.1
      have y := push (d := (j i).d) (center ((j i).entry ha hu).law) m.meas
        (by norm_num : (1:ℝ)^2 ≤ 1) hh le_rfl (by norm_num : (0:ℝ)^2 ≤ 1)
        (by simp;positivity) a.Cnn a.meas a.nn a.le x
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall
        fun z => arrival_nn _ (Jump.path_nn j nw h _ _) _) y.1 ?_
      filter_upwards with z
      simp only [arrival]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rcases le_or_gt 0 (x + m.val z) with hy|hy
      · rw [cut_right hy,cut_right hy]
        exact (ih _ _).resolve_right fun q => (not_lt_of_ge hy) q.2
      · rw [cut_left hy,cut_left hy]
    · rw [cut_left (lt_of_not_ge hx),cut_left (lt_of_not_ge hx)]

theorem compare_observe (ha : 0 < α) (hu : 0 < u) (hh : 0 < h)
    (a : Bound h 1 0 C f) (b : Bound h 1 0 D g)
    (j : ℕ → Jump m α A u v M) (i n : ℕ) (I J : Region)
    (l : ∀ x ∈ I.scaled h, 1 ≤ f x) (r : ∀ x ∈ J.scaled h, 1 ≤ g x)
    (ip : Integrable (fun x => f x * Jump.path j h g i n x) ρ) :
    Jump.observe j h i n I J ≤ (∫ x, f x * Jump.path j h g i n x ∂ρ) := by
  let w := (J.scaled h).indicator (fun _ => (1:ℝ))
  have nw (x : ℝ) : 0 ≤ w x := indicator_nonneg (fun _ _ => zero_le_one) _
  have le (x : ℝ) (_ : 0 ≤ x) : w x ≤ g x := by
    by_cases y : x ∈ J.scaled h
    · exact (indicator_of_mem y _).trans_le (r _ y)
    · exact (indicator_of_notMem y _).trans_le (b.nn _)
  rw [Jump.observe,← integral_indicator (I.measurable h)]
  refine integral_mono_of_nonneg ?_ ip ?_
  · exact Filter.Eventually.of_forall fun x =>
      indicator_nonneg (fun y _ => Jump.path_nn j nw h i n y) x
  filter_upwards with x
  have nn := Jump.path_nn j b.nn h i n x
  by_cases y : x ∈ I.scaled h
  · rw [indicator_of_mem y]
    exact ((path_compare ha hu hh b nw le j i n x).resolve_right
      fun p => (not_lt_of_ge (I.support hh y).1) p.2).trans (le_mul_of_one_le_left nn (l _ y))
  · rw [indicator_of_notMem y];exact mul_nonneg (a.nn _) nn

#print axioms propagated
#print axioms path_compare
#print axioms compare_observe
end AiryODE
