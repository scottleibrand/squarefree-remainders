import AiryUnbounded
import BendPhysical

/-! A free exit for the same unmarked exponential walk. No total variation
bound on the comparison charges is required for the upper estimate. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Bend
variable {H a b σ τ T D : ℝ} {m n i : ℕ} {f : ℝ → ℝ} {s d : ℕ → ℝ}

def initial (σ : ℝ) := cut (fun y => y+σ)

theorem initial_bound (hs : 0 < σ) (hb : σ ≤ b) (hH : 1 ≤ H) :
    Quadratic H ((1+b)*H) (initial σ) := by
  have hp := zero_lt_one.trans_le hH
  have bp := hs.trans_le hb
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Ici,
    indicator_nonneg (fun y hy => add_nonneg hy hs.le),by positivity,?_⟩
  intro y hy
  rw [initial,cut_right hy]
  have p : y ≤ H * (1+(y/H)^2) := by
    rw [← div_le_iff₀' hp]
    nlinarith [sq_nonneg (y/H-1/2)]
  rw [mul_assoc,add_mul,one_mul]
  exact add_le_add p (hb.trans (le_mul_of_one_le_right bp.le
    (one_le_mul_of_one_le_of_one_le hH (by nlinarith [sq_nonneg (y/H)]))))

theorem final_bound (hf : Reward f) (hD : 0 ≤ D) (ub : ∀ y, 0 ≤ y → f y ≤ D)
    (H : ℝ) : Quadratic H D f := by
  refine ⟨hf.meas,hf.nn,hD,?_⟩
  intro y hy
  exact (ub y hy).trans (le_mul_of_one_le_right hD (le_add_of_nonneg_right (sq_nonneg _)))

theorem free (B : Box) (ht : 0 < τ) (T : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {σ : ℝ} (_ : σ ∈ Icc B.a B.b)
      {s d : ℕ → ℝ} {i n : ℕ}, B.fits s d i n → τ*H^2 ≤ n → n ≤ T*H^3 →
    ∀ {D : ℝ} {f : ℝ → ℝ}, Quadratic H D f →
      let w := fun y => (y+σ) * run s (scaled d H) f i n y
      IntegrableOn w (Ici 0) ∧
        (∫ y in Ici 0, w y) ≤ K*D*H^2 * exp (-(costSum s d i n/H^2)) := by
  have bp := B.hb
  obtain ⟨K,N,hk,_,p⟩ := quadratic_upper line (sq_pos_of_pos B.ha) (sq_pos_of_pos bp)
    B.hu B.hv (show 0 ≤ 28*B.b^3 by positivity) ht T
  refine ⟨K*(1+B.b),max 1 N,by positivity,le_max_left _ _,?_⟩
  intro H hN σ hσ s d i n fit l r D f hf
  obtain ⟨ph,e⟩ := max_le_iff.mp hN
  have q := p (one_pos.trans_le ph) e (B.laws s d) i n l r
    (initial_bound (B.ha.trans_le hσ.1) hσ.2 ph) hf
  have i' : (fun y => initial σ y * Jump.path (B.laws s d) H⁻¹ f i n y) =
      (Ici 0).indicator (fun y => (y+σ)*run s (scaled d H) f i n y) := by
    funext y
    rw [fit.path,initial,cut]
    by_cases hy : 0 ≤ y <;> simp [hy]
  dsimp only at q ⊢
  rw [i',integrable_indicator_iff measurableSet_Ici,integral_indicator measurableSet_Ici,
    fit.bill] at q
  exact ⟨q.1,q.2.trans_eq (by ring)⟩

theorem straight_cap (ha : 0 < a) (hs : a ≤ σ) (hf : Reward f) (hm : 0 < m)
    (i : IntegrableOn (fun y => (y+σ)*f y) (Ici 0)) :
    straight σ m f ≤ capCost a / scale m * ∫ y in Ici 0, (y+σ)*f y := by
  have hp := ha.trans_le hs
  cases m with
  | zero => contradiction
  | succ n =>
    rw [ballot hp hf,← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (i.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact mul_nonneg (entrance_pos hp hy n).le (hf.nn _)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact (mul_le_mul_of_nonneg_right (entrance_upper ha hs hy n) (hf.nn _)).trans_eq
      (by ring)

theorem upper (B : Box) (ht : 0 < τ) (T : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {σ : ℝ} (_ : σ ∈ Icc B.a B.b)
      {m : ℕ} (_ : 0 < m) {s d : ℕ → ℝ} {i n : ℕ},
      B.fits s d i n → τ*H^2 ≤ n → n ≤ T*H^3 →
    ∀ {D : ℝ} {f : ℝ → ℝ}, Reward f → 0 ≤ D → (∀ y, 0 ≤ y → f y ≤ D) →
      straight σ m (run s (scaled d H) f i n) ≤
        K*D*H^2 / scale m * exp (-(costSum s d i n/H^2)) := by
  obtain ⟨K,N,hk,hn,e⟩ := free B ht T
  have p := capCost_pos B.ha
  refine ⟨capCost B.a*K,N,mul_pos p hk,hn,?_⟩
  intro H hN σ hσ m hm s d i n fit l t D f hf hD ub
  have hp := one_pos.trans_le (hn.trans hN)
  obtain ⟨i',q⟩ := e hN hσ fit l t (final_bound hf hD ub _)
  refine (straight_cap B.ha hσ.1 (fit.reward hp hf) hm i').trans ?_
  exact (mul_le_mul_of_nonneg_left q (div_nonneg p.le (scale_pos hm).le)).trans_eq
    (by ring)

#print axioms free
#print axioms straight_cap
#print axioms upper
end AiryODE.Bend
