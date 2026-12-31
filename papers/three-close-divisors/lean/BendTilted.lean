import BendSuffix

/-! Upper theorem with exponential terminal rewards. Neither the number
of discarded steps at the first join nor any variation bound enters. -/
noncomputable section
open Real Set
namespace AiryODE.Bend
variable {B : Box} {s q d : ℕ → ℝ} {f : ℝ → ℝ}
  {m n i k : ℕ} {t x b σ C K τ H W δ : ℝ}

theorem tilt_small (hH : 0 < H) (v : 2*B.b*maxTilt B τ ≤ H)
    (h : t*H ≤ maxTilt B τ) : t*B.b ≤ 1/2 := by
  have u := mul_le_mul_of_nonneg_left h B.hb.le
  rw [← mul_le_mul_iff_left₀ hH]
  linarith only [u,v]

theorem safe.tip_bound (a : safe b s q i n) (ht : 0 ≤ t) (hb : t*b ≤ 1/2)
    (e : t ≤ Bend.total q i n) (w : n*t^2 ≤ W)
    (hc : 0 < C) (nf : ∀ y, 0 ≤ f y) (le : ∀ y, 0 ≤ y → f y ≤ C*tip t y)
    (x : ℝ) (hx : 0 ≤ x) :
    run s q f i n x ≤ C * exp (2*b^2*W) := by
  have h := restart a ht hb hc nf le x hx
  rw [show debt q i n t = 0 from max_eq_left (sub_nonpos.mpr e),
    tip,zero_mul,exp_zero,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg b)])) hc.le)

theorem split_loss {D e e' p : ℝ} (h : e ≤ e'+p)
    (hc : 0 < C) (hk : 0 < K) (hm : 0 < m) (x H : ℝ) :
    C * exp D * K * (1+x)^2 * H^2 / scale m * exp (-e') ≤
      C * (K * exp (D+p)) * (1+x)^2 * H^2 / scale m * exp (-e) := by
  have pm := scale_pos hm
  calc
    _ = C*K*(1+x)^2*H^2/scale m * exp (D+-e') := by rw [exp_add]; ring
    _ ≤ C*K*(1+x)^2*H^2/scale m * exp (D+p+-e) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) (by positivity)
    _ = _ := by rw [exp_add (D+p)]; ring

theorem tilted_upper (B : Box) (ht : 0 < τ) (T W : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {σ : ℝ} {s q d : ℕ → ℝ} {m j n k : ℕ},
      Span B τ T H σ s q d m j n → safe B.b s q (m+j+n) k →
    ∀ {t : ℝ}, 0 ≤ t → t*H ≤ maxTilt B τ → k*t^2 ≤ W →
    ∀ {f : ℝ → ℝ} {C x : ℝ}, 0 < C → (∀ y, 0 ≤ f y) →
      (∀ y, 0 ≤ y → f y ≤ C*tip t y) → 0 ≤ x →
      run s q f 0 (m+j+n+k) x ≤ C*K*(1+x)^2 * H^2 / scale m *
        exp (-(costSum s d (m+j) n/H^2)) := by
  obtain ⟨K,N,hk,hn,u⟩ := span_upper B (half_pos ht) T
  let D := 2*B.b^2 * remainder B τ W
  refine ⟨K*exp (D+omitted B τ),max N (max (4/τ) (2*B.b*maxTilt B τ)),
    by positivity,hn.trans (le_max_left _ _),?_⟩
  intro H hN σ s q d m j n k a b t tp th w f C x hc nf le hx
  obtain ⟨z,v⟩ := max_le_iff.mp hN
  obtain ⟨v₁,v₂⟩ := max_le_iff.mp v
  have h1 := hn.trans z
  obtain ⟨l,r,rfl,al,g,e,ec,ew⟩ := a.split ht h1 v₁ b tp th w
  have h := g.tip_bound tp (tilt_small (one_pos.trans_le h1) v₂ th) e ew hc nf le
  rw [show m+j+(l+r)+k = m+j+l+(r+k) by omega,run_add,zero_add]
  exact (u z al (run_nn nf s q (m+j+l) (r+k)) (by positivity) h hx).trans
    (split_loss ec hc hk a.first x H)

def base (δ : ℝ) := exp (-(3/2)*log δ)

theorem power_price (hδ : 0 < δ) (hH : 0 < H) (a : δ*H^3 ≤ m) (e : ℝ) :
    H^2/scale m * exp (-e) ≤ base δ * exp (-e - 5/6 * log (H^3)) := by
  have p : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) a
  have sp := scale_pos (Nat.cast_pos.mp p)
  have u := log_le_log (by positivity : 0 < δ*H^3) a
  rw [log_mul hδ.ne' (by positivity),log_pow] at u
  have v : log (scale m) = 3/2*log m := by
    rw [scale,log_mul p.ne' (by positivity),log_sqrt p.le]
    ring
  unfold base
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (exp_pos _).ne',log_exp,log_div (by positivity) sp.ne',v,log_pow,
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,log_pow]
  push_cast at *
  linarith only [u]

/-- A single polynomial correction, with all constants independent of
the particular walk, tilt, starting point and number of discarded joins. -/
theorem physical_upper (B : Box) (ht : 0 < τ) (hδ : 0 < δ) (T W : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {σ : ℝ} {s q d : ℕ → ℝ} {m j n k : ℕ},
      Span B τ T H σ s q d m j n → δ*H^3 ≤ m → safe B.b s q (m+j+n) k →
    ∀ {t : ℝ}, 0 ≤ t → t*H ≤ maxTilt B τ → k*t^2 ≤ W →
    ∀ {f : ℝ → ℝ} {C x : ℝ}, 0 < C → (∀ y, 0 ≤ f y) →
      (∀ y, 0 ≤ y → f y ≤ C*tip t y) → 0 ≤ x →
      run s q f 0 (m+j+n+k) x ≤ C*K*(1+x)^2 *
        exp (-(costSum s d (m+j) n/H^2) - 5/6 * log (H^3)) := by
  obtain ⟨K,N,hk,hn,u⟩ := tilted_upper B ht T W
  refine ⟨K*base δ,N,mul_pos hk (exp_pos _),hn,?_⟩
  intro H hN σ s q d m j n k a hm b t tp th w f C x hc nf le hx
  refine (u hN a b tp th w hc nf le hx).trans ?_
  have p := power_price hδ (one_pos.trans_le (hn.trans hN)) hm (costSum s d (m+j) n/H^2)
  rw [mul_div_assoc,mul_assoc (C*K*(1+x)^2)]
  exact (mul_le_mul_of_nonneg_left p (by positivity)).trans_eq (by ring)

#print axioms safe.tip_bound
#print axioms tilted_upper
#print axioms power_price
#print axioms physical_upper
end AiryODE.Bend
