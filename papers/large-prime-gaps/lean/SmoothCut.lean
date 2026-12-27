import SmoothProduct

namespace Protected.Moment
open Finset Real Filter
noncomputable section

lemma ll : Tendsto (fun q : ℕ => log (log q)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma ll_mono {y p : ℕ} (h : 2 ≤ y) (u : y ≤ p) :
    log (log y) ≤ log (log p) := by
  have a : (1:ℝ) < y := Nat.one_lt_cast.mpr h
  exact log_le_log (log_pos a) (log_le_log (by linarith) (Nat.cast_le.mpr u))

theorem light {D : ℝ} (sd : D * log 2 < 1) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ (k y n : ℕ), 0 < k → (k:ℝ) ≤ D*log (log q) →
      (∏ p ∈ past q, cost (rate y p) k n) ≤ (q:ℝ) := by
  have s := suppress _ sd (100+8*D^2)
  filter_upwards [ll.eventually s,ll.eventually (eventually_ge_atTop 1)] with q h g
  intro pr k y n kp lim
  have q1 : (1:ℝ) < q := Nat.one_lt_cast.mpr pr.one_lt
  have pq := log_pos q1
  have A : (2:ℝ)^k ≤ exp (D*log 2*log (log q)) := by
    rw [←Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    exact (mul_le_mul_of_nonneg_right lim (by linarith [two_log] : 0 ≤ log 2)).trans_eq (by ring)
  have B : 26 + 8*(k:ℝ)^2 + 32*log (2*log q) ≤ (100+8*D^2)*(log (log q))^2 := by
    rw [log_mul (by norm_num) pq.ne']
    have z := pow_le_pow_left₀ (Nat.cast_nonneg k) lim 2
    rw [mul_pow] at z
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have nn := log_nonneg (show 1 ≤ 2*log q by
    linarith [two_log,log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast pr.two_le : (2:ℝ) ≤ q)])
  have r := (mul_le_mul A B (by positivity) (exp_pos _).le).trans h
  rw [exp_log pq] at r
  exact (combined kp pr y n).trans ((exp_le_exp.mpr r).trans_eq (exp_log (by linarith : (0:ℝ) < q)))

theorem tune {γ c : ℝ} (pg : 0 < γ) (pc : 0 < c) (lt : c*log 2 < γ) :
    ∀ᶠ y : ℕ in atTop, 2 ≤ y ∧ ∃ k : ℕ, 0 < k ∧ 3+c*log (log y) ≤ γ*k ∧
      ∀ q ≥ y, q.Prime → ∀ n, (∏ p ∈ past q, cost (rate y p) k n) ≤ (q:ℝ) := by
  have l2 : 0 < log 2 := by linarith [two_log]
  obtain ⟨D,lo,hi⟩ := exists_between ((div_lt_div_iff₀ pg l2).mpr
    (show c*log 2 < 1*γ by linarith))
  have pd : 0 < D := lt_trans (by positivity) lo
  have sd := (lt_div_iff₀ l2).mp hi
  have g : 0 < γ*D-c := by linarith [(div_lt_iff₀ pg).mp lo]
  obtain ⟨N,hn⟩ := eventually_atTop.1 (light sd)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
    ll.eventually (eventually_ge_atTop ((3+γ)/(γ*D-c)))] with y hN y2 hy
  let k := ⌊D*log (log y)⌋₊
  have t := (div_le_iff₀ g).mp hy
  have pos : 0 ≤ log (log y) := (show 0 ≤ (3+γ)/(γ*D-c) by positivity).trans hy
  have v : 3+c*log (log y) ≤ γ*k := by
    have low : D*log (log y) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [mul_lt_mul_of_pos_left low pg]
  have kp : 0 < k := by
    by_contra! ne
    have e : k = 0 := by omega
    rw [e,Nat.cast_zero,mul_zero] at v
    linarith [mul_nonneg pc.le pos]
  exact ⟨y2,k,kp,v,fun q hq pr n => hn q (hN.trans hq) pr k y n kp
    ((Nat.floor_le (mul_nonneg pd.le pos)).trans
      (mul_le_mul_of_nonneg_left (ll_mono y2 hq) pd.le))⟩

#print axioms tune
end
end Protected.Moment
