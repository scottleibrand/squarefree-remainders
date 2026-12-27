import SmoothSum

namespace Protected.Moment
open Real Finset Filter
noncomputable section

/-- The exponent profile of a modulus concerns its largest prime factor.
Copies may be bounded separately at each of these primes. -/
theorem repeated {β c : ℝ} (pc : 0 < c) (lt : c*log 2 + β < 1) :
    ∀ᶠ y : ℕ in atTop, ∀ (H : ℕ) (d a : ℕ → ℕ) (F : Finset ℕ),
    (∀ i ∈ F, 1 < d i) → (∀ i ∈ F, d i ∣ H) →
    (∀ q ≥ y, q.Prime → ∃ m : ℕ, Copies d F q m ∧ (m:ℝ) ≤ exp (β*log q)) →
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD d i]) →
    (leftOver d a F y H : ℝ) ≤ H * exp (-(c*log (log y)) * log y) := by
  obtain ⟨γ,lo,hi⟩ := exists_between (show c*log 2 < 1-β by linarith)
  have pg : 0 < γ := lt_trans (mul_pos pc (by linarith [two_log])) lo
  have pos : 0 < 1-β-γ := by linarith
  have tg : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,tail_bound pg pc lo,tg.eventually (eventually_ge_atTop (log 4/(1-β-γ)))]
    with y y0 h yy
  intro H d a F nz per ok cover
  obtain ⟨n,hn⟩ := (insert y (F.image d)).exists_nat_subset_range
  have ge := (mem_range.mp (hn (mem_insert_self ..))).le
  let C := fun q : ℕ => exp (β*log q) / (q-1:ℝ)
  refine h n H d a F C ge (fun i hi => ⟨nz i hi,mem_range.mp
    (hn (mem_insert_of_mem (mem_image_of_mem _ hi)))⟩) per ?_ cover
  intro q hq
  have pr := (in_past.mp (mem_sdiff.mp hq).1).2
  have yq : y ≤ q := le_of_not_gt fun l => (mem_sdiff.mp hq).2 (in_past.mpr ⟨l,pr⟩)
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast pr.two_le
  have qpos : (0:ℝ) < q := by linarith
  have pn : 0 < (q:ℝ)-1 := by linarith
  obtain ⟨m,mc,lim⟩ := ok q yq pr
  have z := bill pr mc
  refine ⟨⟨div_nonneg (exp_pos _).le pn.le,fun G sub hs =>
    (z.2 G sub hs).trans (div_le_div_of_nonneg_right lim pn.le)⟩,?_⟩
  have logq := (div_le_iff₀ pos).mp (yy.trans (log_le_log (Nat.cast_pos.mpr y0) (Nat.cast_le.mpr yq)))
  have w : 4 * exp (β*log q) ≤ exp (-γ*log q) * q := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num)
      (exp_pos _).ne',log_mul (exp_pos _).ne' qpos.ne',log_exp,log_exp]
    linarith
  unfold C
  rw [← mul_div_assoc,div_le_iff₀ pn]
  linarith [mul_le_mul_of_nonneg_left q2 (exp_pos (-γ*log q)).le]

theorem distinct {c : ℝ} (pc : 0 < c) (lt : c*log 2 < 1) :
    ∀ᶠ y : ℕ in atTop, ∀ (H : ℕ) (a : ℕ → ℕ) (F : Finset ℕ),
    (∀ i ∈ F, 1 < i) → (∀ i ∈ F, i ∣ H) →
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD i]) →
    (leftOver id a F y H : ℝ) ≤ H * exp (-(c*log (log y)) * log y) := by
  filter_upwards [repeated (β := 0) pc (by linarith)] with y h
  intro H a F nz per cover
  refine h H id a F nz per ?_ cover
  intro p _ _
  refine ⟨1,fun r => ?_,by simp⟩
  exact card_le_one.mpr fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

#print axioms repeated
#print axioms distinct
end
end Protected.Moment
