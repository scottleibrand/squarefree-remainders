import BendGuard
import BendBuffer

/-! Uniform displaced entrance and a fully charged segment. An arbitrary
piece may intervene, and all the retained charges may be lower bounds. -/
noncomputable section
open MeasureTheory Real Set
namespace AiryODE.Bend
variable {B : Box} {s q d r : ℕ → ℝ} {i m j n : ℕ} {f g : ℝ → ℝ}
  {C D H σ τ T x : ℝ}

theorem run_dominate (a : ∀ k, i ≤ k → k < i+n → 0 < s k ∧ 0 ≤ r k ∧ r k ≤ q k)
    (nf : ∀ y, 0 ≤ f y) (hg : Reward g)
    (le : ∀ y, 0 ≤ y → f y ≤ C*g y) (x : ℝ) (hx : 0 ≤ x) :
    run s q f i n x ≤ C*run s r g i n x := by
  induction n generalizing i x with
  | zero => exact le _ hx
  | succ n ih =>
    obtain ⟨hs,hr,hq⟩ := a i le_rfl (by omega)
    let := noise_prob hs
    have u (k : ℕ) (l : i+1 ≤ k) (z : k < i+1+n) := a k (by omega) (by omega)
    have v := run_reward (fun k l z => ⟨(u k l z).1,(u k l z).2.1⟩) hg
    rw [run,run,step,step,kernel,kernel,cut_right hx,cut_right hx,← integral_const_mul]
    have b : Integrable (fun z => C * arrival (r i) (run s r g (i+1) n)
        (x+id z)) (noise (s i)) := by
      refine (integrable_const (1:ℝ) |>.mono' ?_ ?_).const_mul C
      · exact ((v.pay hr).meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun z => (v.pay hr).bound _
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      Smoothing.arrival_nn _ (run_nn nf _ _ _ _) (x+id z)) b ?_
    filter_upwards with z
    rcases le_or_gt 0 (x+id z) with h|h
    · rw [arrival,arrival,cut_right h,cut_right h,mul_left_comm C]
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq) h))
        (ih u _ h) (run_nn nf _ _ _ _ _) (exp_pos _).le
    · simp only [arrival,cut_left h,mul_zero,le_refl]

theorem scale_mono : Monotone scale := by
  intro k l e
  exact mul_le_mul (Nat.cast_le.mpr e) (sqrt_le_sqrt (Nat.cast_le.mpr e)) (by positivity)
    (by positivity)

def mainCharge (d : ℕ → ℝ) (H : ℝ) (i k : ℕ) :=
  if k < i then 0 else scaled d H k

theorem main_run (s d : ℕ → ℝ) (H : ℝ) (i n k : ℕ) (p : k ≤ i) (f : ℝ → ℝ) :
    run s (mainCharge d H k) f i n = run s (scaled d H) f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih _ (by omega),mainCharge,ite_eq_right (not_lt.mpr p)]

/-- From m straight steps through j unrestricted steps to n uniformly
charged steps. The comparison array d is used only on the latter. -/
structure Span (B : Box) (τ T H σ : ℝ) (s q d : ℕ → ℝ) (m j n : ℕ) : Prop where
  mean : σ ∈ Icc B.a B.b
  first : 0 < m
  flat : ∀ k < m, s k = σ ∧ 0 ≤ q k
  join : safe B.b s q m j
  fit : B.fits s d (m+j) n
  time : τ*H^2 ≤ n
  last : (n:ℝ) ≤ T*H^3
  compare : ∀ k, m+j ≤ k → k < m+j+n → scaled d H k ≤ q k

theorem Span.capped (a : Span B τ T H σ s q d m j n) (hH : 0 < H)
    (nf : ∀ y, 0 ≤ f y) (le : ∀ y, 0 ≤ y → f y ≤ C)
    (hx : 0 ≤ x) :
    run s q f 0 (m+j+n) x ≤ C*(step σ 0)^[m]
      (run s (mainCharge d H (m+j))
        (run s (scaled d H) (fun _ => 1) (m+j) n) m j) x := by
  let r := mainCharge d H (m+j)
  have p (k : ℕ) (_ : 0 ≤ k) (h : k < 0+(m+j+n)) : 0 < s k ∧ 0 ≤ r k ∧ r k ≤ q k := by
    unfold r mainCharge
    by_cases b : k < m+j
    · rw [ite_eq_left b]
      rcases lt_or_ge k m with z|z
      · obtain ⟨u,v⟩ := a.flat k z
        exact ⟨u.symm ▸ (B.ha.trans_le a.mean.1),le_rfl,v⟩
      have c := a.join k z b
      exact ⟨c.1,le_rfl,c.2.2⟩
    rw [ite_eq_right b]
    have z := a.fit k (by omega) (by omega)
    exact ⟨B.ha.trans_le z.1.1,mul_nonneg (B.hu.le.trans z.2.1) (by positivity),
      a.compare k (by omega) (by omega)⟩
  have h := run_dominate p nf reward_one (fun y hy => by simpa using le y hy) x hx
  have a' (k : ℕ) (_ : 0 ≤ k) (l : k < 0+m) : s k = σ ∧ r k = 0 :=
    ⟨(a.flat k (by omega)).1,ite_eq_left (by omega)⟩
  conv_rhs at h =>
    rhs
    rw [run_add,zero_add,main_run _ _ _ _ _ _ le_rfl,run_add,zero_add,run_const a']
  exact h

theorem Span.safe_gap (a : Span B τ T H σ s q d m j n) :
    safe B.b s (mainCharge d H (m+j)) m j := by
  intro k l h
  exact ⟨(a.join k l h).1,(a.join k l h).2.1,by rw [mainCharge,ite_eq_left h]⟩

theorem shift_le (a : σ ∈ Icc B.a B.b) (hx : 0 ≤ x) :
    shiftCost σ x ≤ (32*exp 3*((1+B.b)/B.a)^2)*(1+x)^2 := by
  have h := B.ha
  have hb := B.hb
  have hs := h.trans_le a.1
  rw [shiftCost,mul_assoc (32*exp 3),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (by nlinarith [a.2]) h a.1

theorem span_upper (B : Box) (ht : 0 < τ) (T : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {σ : ℝ} {s q d : ℕ → ℝ} {m j n : ℕ},
      Span B τ T H σ s q d m j n →
    ∀ {f : ℝ → ℝ} {C x : ℝ}, (∀ y, 0 ≤ f y) → 0 ≤ C →
      (∀ y, 0 ≤ y → f y ≤ C) → 0 ≤ x →
      run s q f 0 (m+j+n) x ≤ C*K*(1+x)^2 * H^2 / scale m *
        exp (-(costSum s d (m+j) n/H^2)) := by
  obtain ⟨K,N,hk,hn,u⟩ := free B ht T
  have ha := B.ha
  have hb := B.hb
  have pc := capCost_pos B.ha
  let R := 32*exp 3*((1+B.b)/B.a)^2
  refine ⟨R*capCost B.a*K,N,by unfold R;positivity,hn,?_⟩
  intro H hN σ s q d m j n a f C x nf hc le hx
  have ph := one_pos.trans_le (hn.trans hN)
  have hs := B.ha.trans_le a.mean.1
  have gm := a.fit.reward ph reward_one
  have f1 := final_bound reward_one (show (0:ℝ) ≤ 1 by norm_num) (fun _ _ => le_rfl) H
  obtain ⟨iv,e⟩ := u hN ⟨B.hab,le_rfl⟩ a.fit a.time a.last f1
  obtain ⟨iw,v⟩ := guard hs a.mean.2 a.safe_gap gm iv
  have gf := a.safe_gap.reward gm
  have hm := a.first
  have mp : 0 < count σ x + m := by omega
  have sc := scale_pos hm
  have h1 := straight_cap B.ha a.mean.1 gf mp iw
  have h2 := div_le_div_of_nonneg_left pc.le sc
    (scale_mono (Nat.le_add_left m (count σ x)))
  have h3 := mul_le_mul h2 (v.trans e) (by
    apply setIntegral_nonneg measurableSet_Ici
    intro y hy
    exact mul_nonneg (add_nonneg hy hs.le) (gf.nn _)) (by positivity)
  refine (a.capped ph nf le hx).trans ?_
  refine (mul_le_mul_of_nonneg_left (buffer hs hx gf hm) hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h3)
    (shift_pos hs hx).le) hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (shift_le a.mean hx) (by positivity)) hc).trans_eq ?_
  unfold R
  ring

#print axioms run_dominate
#print axioms Span.capped
#print axioms shift_le
#print axioms span_upper
end AiryODE.Bend
