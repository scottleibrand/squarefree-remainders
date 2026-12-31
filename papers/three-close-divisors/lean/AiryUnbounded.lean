import AiryCompare

/-! Two-sided estimates for quadratically bounded, possibly nonintegrable
endpoint weights and the case of completely free endpoints. -/
noncomputable section
open MeasureTheory Real Set
namespace AiryODE
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [IsLocallyFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
  {α A u v M τ T V H R : ℝ}

theorem quadratic_spectral (m : Model ρ X) (ha : 0 < α) (haA : α ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (I J : Region) (ht : 0 < τ) (hT : 0 ≤ T) :
    ∃ c K N : ℝ, 0 < c ∧ 0 < K ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) (j : ℕ → Jump m α A u v M)
      (i n : ℕ), τ*H^2 ≤ n → n ≤ T*H^3 →
      Jump.tv (fun k => j (i+k)) n ≤ V →
    ∀ {C D : ℝ} {f g : ℝ → ℝ}, Quadratic H C f → Quadratic H D g →
      (∀ x ∈ I.scaled H⁻¹, 1 ≤ f x) → (∀ x ∈ J.scaled H⁻¹, 1 ≤ g x) →
      let w := fun x => f x * Jump.path j H⁻¹ g i n x
      let e := Jump.bill j i n / H^2
      Integrable w ρ ∧ c*H*exp (-e) ≤ (∫ x, w x ∂ρ) ∧
        (∫ x, w x ∂ρ) ≤ K*C*D*H*exp (-e) := by
  obtain ⟨K,P,hk,hp,q⟩ := quadratic_upper m ha (ha.trans_le haA) hu (hu.trans_le huv) hm ht T
  obtain ⟨L,N,_,hn,r⟩ := forward_spectral m ha haA hu huv hm hv I J ht hT
  refine ⟨exp (-L),K,max N P,exp_pos _,hk,hn.trans_le (le_max_left _ _),?_⟩
  intro H hH hN j i n l t w C D f g a b left right
  obtain ⟨h1,h2⟩ := max_le_iff.mp hN
  obtain ⟨int,top⟩ := q hH h2 j i n l t a b
  have bot := (r hH h1 j i n l t w).1
  rw [sub_eq_add_neg,exp_add,← mul_assoc,mul_comm H] at bot
  exact ⟨int,bot.trans (compare_observe ha hu (inv_pos.mpr hH) a.bound b.bound
    j i n I J left right int),top⟩

def coreRegion : Region where
  set := Ico 1 2
  meas := measurableSet_Ico
  R := 2
  lo := 1
  hi := 2
  pos := by norm_num
  gap := by norm_num
  outside := Ico_subset_Ico (by norm_num) le_rfl
  inside := Subset.rfl

theorem free_spectral (m : Model ρ X) (ha : 0 < α) (haA : α ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (ht : 0 < τ) (hT : 0 ≤ T) :
    ∃ c K N : ℝ, 0 < c ∧ 0 < K ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) (j : ℕ → Jump m α A u v M)
      (i n : ℕ), τ*H^2 ≤ n → n ≤ T*H^3 →
      Jump.tv (fun k => j (i+k)) n ≤ V →
      let w := Jump.path j H⁻¹ (fun _ => 1) i n
      let e := Jump.bill j i n / H^2
      Integrable w ρ ∧ c*H*exp (-e) ≤ (∫ x, w x ∂ρ) ∧
        (∫ x, w x ∂ρ) ≤ K*H*exp (-e) := by
  obtain ⟨c,K,N,hc,hk,hn,r⟩ := quadratic_spectral m ha haA hu huv hm hv
    coreRegion coreRegion ht hT
  refine ⟨c,K,N,hc,hk,hn,?_⟩
  intro H hH hN j i n l t w
  simpa only [one_mul,mul_one] using r hH hN j i n l t w
    (quadratic_one H) (quadratic_one H) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- No tail regularity of the jump laws beyond the third moment is needed
to obtain simultaneous inverse-square savings at both ends. -/
theorem quadratic_tail (hH : 0 < H) (hr : 0 < R) :
    Quadratic H ((H/R)^2) ((Ici R).indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator measurableSet_Ici,
    fun x => indicator_nonneg (fun _ _ => zero_le_one) _,sq_nonneg _,?_⟩
  intro x _
  rcases le_or_gt R x with p|p
  · rw [indicator_of_mem (mem_Ici.mpr p)]
    have a : 1 ≤ H/R*(x/H) := by
      rw [show H/R*(x/H) = x/R by field_simp,one_le_div hr]
      exact p
    rw [mul_add,mul_one,← mul_pow]
    nlinarith [sq_nonneg (H/R)]
  rw [indicator_of_notMem (notMem_Ici.mpr p)]
  positivity

#print axioms quadratic_spectral
#print axioms free_spectral
#print axioms quadratic_tail
end AiryODE
