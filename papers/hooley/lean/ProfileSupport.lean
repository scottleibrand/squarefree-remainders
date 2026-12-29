import ProfileApprox

/-! Any limit of finite partitions has a continuous frequency profile.
One polynomial approximation works simultaneously on all such limits. -/
noncomputable section
open Real Filter Topology DeltaLimit
namespace DivisorProfile

def Supported (s : Space) (f : ℝ → ℂ) : Prop :=
  ∃ a : ℕ → Pieces, Tendsto (fun i => (a i).state) atTop (𝓝 s) ∧
    ∀ u, Tendsto (fun i => (a i).spectrum u) atTop (𝓝 (f u))

lemma Pieces.bound (p : Pieces) (u : ℝ) : ‖p.spectrum u‖ ≤ 1 := by
  rw [spectrum,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => bit_norm _ _)

lemma Pieces.lip (p : Pieces) (u v : ℝ) :
    ‖p.spectrum u - p.spectrum v‖ ≤ (2*π)*‖u-v‖ := by
  refine (prod_diff _ _ _ (fun _ _ => bit_norm _ _) (fun _ _ => bit_norm _ _)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 2*π*‖u-v‖) p.cap)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [bit,bit,← sub_div,add_sub_add_left_eq_sub,norm_div,Complex.norm_ofNat,
    Real.norm_eq_abs]
  refine (half_le_self (norm_nonneg _)).trans ?_
  refine ((wave_dist _ _).trans (min_le_right _ _)).trans_eq ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_neg,abs_of_nonneg (p.unit i hi).1,
    abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

variable {s : Space} {f : ℝ → ℂ}

lemma Supported.bound (h : Supported s f) (u : ℝ) : ‖f u‖ ≤ 1 := by
  obtain ⟨a,_,ha⟩ := h
  exact le_of_tendsto' (ha u).norm fun i => (a i).bound u

lemma Supported.cont (h : Supported s f) : Continuous f := by
  obtain ⟨a,_,ha⟩ := h
  have k : LipschitzWith ⟨2*π,by positivity⟩ f := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro u v
    exact le_of_tendsto' ((ha u).sub (ha v)).norm fun i => (a i).lip _ _
  exact k.continuous

lemma prime_support {x n : ℕ} (h : Valid x n) : Supported (point x n) (simple x n) :=
  ⟨fun _ => Pieces.ofPrimes h,tendsto_const_nhds,fun _ => tendsto_const_nhds⟩

theorem shared_approx {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ F : Space → ℝ → ℂ, Continuous (fun z : Space × ℝ => F z.1 z.2) ∧
      ∀ s f, Supported s f → ∀ u, |u| ≤ R →
        ‖F s u‖ ≤ 2 ∧ ‖f u - F s u‖ ≤ ε := by
  obtain ⟨F,hF,h⟩ := pieces_approx hR he he'
  refine ⟨F,hF,?_⟩
  intro s f hs u hu
  have b := hs.bound u
  obtain ⟨a,ha,hat⟩ := hs
  have t : Tendsto (fun i => F (a i).state u) atTop (𝓝 (F s u)) :=
    (hF.tendsto (s,u)).comp (ha.prodMk_nhds tendsto_const_nhds)
  have hh := le_of_tendsto' ((hat u).sub t).norm fun i => h (a i) u hu
  refine ⟨?_,hh⟩
  rw [norm_sub_rev] at hh
  exact (norm_le_norm_sub_add _ (f u)).trans ((add_le_add (hh.trans he') b).trans_eq (by ring))

#print axioms shared_approx
end DivisorProfile
