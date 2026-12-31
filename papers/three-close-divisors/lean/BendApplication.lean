import BendTrims
namespace TripleBend
open Real Filter TripleCount TripleEntropy AiryODE
noncomputable section
variable {v : ℝ} {K : ℕ}

theorem spectral (h : RootRate v) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop,
    ∀ (s A : ℝ), 0 ≤ s → 0 ≤ A → (K:ℝ)*s^2 ≤ 1 →
      walk (rates v K) s (bendIndex v K) 0 A ≤
        D * (1+A)^2 * exp (-(totalAiry v K / (height v K)^2) - 5/6 * log (height v K ^ 3)) := by
  have c := positiveCentre h
  obtain ⟨D,N,d,_,spec⟩ := Bend.novel_upper (corridor h) (τ:=1) zero_lt_one c
    (2*centre v) (1/centre v) (by positivity)
  refine ⟨D,d,?_⟩
  filter_upwards [(heightTop h).eventually (eventually_ge_atTop N),spanWide h] with K k big
  obtain ⟨pk,e,w⟩ := big
  intro s A p a u
  have el : centre v * (height v K)^3 ≤ elbow K := by
    rw [cubeHeight h,mul_div_cancel₀ _ c.ne']
    linarith [(elbowSize K).1,Nat.cast_nonneg (α:=ℝ) K]
  have eq : elbow K + 0 + spanSize v K = bendIndex v K := by
    rw [Nat.add_zero,spanSize,Nat.add_sub_of_le e]
  have steps : (spanSize v K:ℝ) ≤ 2*centre v*(height v K)^3 := by
    rw [cubeHeight h,mul_assoc,mul_div_cancel₀ _ c.ne',spanSize,Nat.cast_sub e]
    linarith only [sizeCap h K,Nat.cast_nonneg (α:=ℝ) (elbow K)]
  have tick : s^2 * height v K ^ 3 ≤ 1/centre v := by
    rw [cubeHeight h,←mul_div_assoc,mul_comm]
    exact div_le_div_of_nonneg_right u c.le
  have result := spec k (m:=elbow K) (j:=0) (n:=spanSize v K) (k:=0)
    (ratesPos h K) (rateInc h K) (firstFit h K) el (firstSlots v e) (corridorFit h pk e)
    (by rw [one_mul];exact w) steps
    (fun i lo hi => chargeBelow h pk lo (eq ▸ hi)) (by rw [Nat.cast_zero]; exact (Nat.cast_nonneg _).trans steps)
    p tick a
  rw [Nat.add_zero,eq] at result
  exact result

lemma powerPrice (h : RootRate v) (pk : 0 < K) :
    log (K+1:ℝ) ≤ log (height v K ^ 3) := by
  have c := positiveCentre h
  have u := (centreRange h.range h.eq).2.2
  rw [cubeHeight h]
  apply log_le_log (by positivity)
  rw [le_div_iff₀ c]
  have j : (1:ℝ) ≤ K := by exact_mod_cast pk
  linarith only [j, mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ K+1 by positivity)]

theorem longPrice (h : RootRate v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop, ∀ (A s : ℝ), 1 ≤ A → 0 ≤ s → (K:ℝ)*s^2 ≤ 1 →
      walk (rates v K) s (bendIndex v K) 0 A ≤
        D*(1+A)^3 * exp (s*A - intrinsic v*root3 K - 5/6*log (K+1:ℝ)) := by
  obtain ⟨D,d,b⟩ := spectral h
  refine ⟨D*exp (remainder v),by positivity,?_⟩
  filter_upwards [b,spanWide h,(heightTop h).eventually (eventually_ge_atTop 1)] with K e m u
  intro A s a t small
  have ap := zero_le_one.trans a
  refine (e s A t ap small).trans ?_
  rw [mul_right_comm D (exp (remainder v)), mul_assoc (D * (1 + A)^3), ←exp_add]
  have p := exactCost h m.1 m.2.1 u
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1+A)
      (by norm_num : 2 ≤ (3:ℕ))) d.le
  exact exp_le_exp.mpr (by linarith only [p,powerPrice h m.1,mul_nonneg t ap])

end
end TripleBend
#print axioms TripleBend.spectral
#print axioms TripleBend.longPrice
