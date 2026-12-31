import AiryEnvelope

/-! A pointwise one-sided Taylor estimate, uniform in both the observation point
and the jump. No grid trace lemma and no fourth derivative are needed. -/
noncomputable section
open Real Set
namespace AiryODE

theorem increment {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (a b : ℝ) :
    ∃ t, |t-a| ≤ |b-a| ∧ f b - f a = g t * (b-a) := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨t,ht,e⟩ := chord h (fun x _ => hd x)
    exact ⟨t,by rw [abs_of_pos (sub_pos.mpr ht.1),abs_of_pos (sub_pos.mpr h)]; linarith [ht.2],e⟩
  · exact ⟨a,by simp [h],by simp [h]⟩
  · obtain ⟨t,ht,e⟩ := chord h (fun x _ => hd x)
    exact ⟨t,by rw [abs_of_neg (sub_neg.mpr ht.2),abs_of_neg (sub_neg.mpr h)]; linarith [ht.1],
      by linarith only [e]⟩

def poly (t h : ℝ) := F t + G t * h + (J t / 2) * h^2

theorem taylor {t h C : ℝ} (hc : 0 ≤ C) (bd : ∀ s, |s-t| ≤ |h| → |K s| ≤ C) :
    |F (t+h) - poly t h| ≤ C * |h|^3 := by
  let r := fun s => F s - poly t (s-t)
  let v := fun s => G s - (G t + J t*(s-t))
  let w := fun s => J s - J t
  have dr (x : ℝ) : HasDerivAt r (v x) x := by
    have d := (hasDerivAt_id' x).sub_const t
    have p := (dF x).sub (((d.const_mul (G t)).const_add (F t)).add
      ((d.pow 2).const_mul (J t/2)))
    convert p using 1
    · funext s; rfl
    · simp only [v]; ring
  have dv (x : ℝ) : HasDerivAt v (w x) x := by
    have p := (dG x).sub ((((hasDerivAt_id' x).sub_const t).const_mul (J t)).const_add (G t))
    rw [mul_one] at p
    exact p
  obtain ⟨a,ha,e⟩ := increment dr t (t+h)
  rw [add_sub_cancel_left] at ha e
  have rt : r t = 0 := by simp [r,poly]
  rw [rt,sub_zero] at e
  obtain ⟨b,hb,d⟩ := increment dv t a
  have vt : v t = 0 := by simp [v]
  rw [vt,sub_zero] at d
  obtain ⟨s,hs,f⟩ := increment dJ t b
  have z : w b = K s * (b-t) := f
  have q : F (t+h) - poly t h = r (t+h) := by simp [r]
  rw [q,e,d,z,abs_mul,abs_mul,abs_mul]
  have u := mul_le_mul (bd s (hs.trans (hb.trans ha))) (hb.trans ha) (abs_nonneg _) hc
  have a' := mul_le_mul u ha (abs_nonneg _) (mul_nonneg hc (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_right a' (abs_nonneg h)).trans (le_of_eq (by ring))

def killed (s : ℝ) := if 0 ≤ s then F s else 0
theorem killed_nonneg (s : ℝ) : 0 ≤ killed s := by
  unfold killed
  split
  · exact F_nonneg (by assumption)
  · exact le_rfl

theorem small_jump : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ t ≥ 0, ∀ h : ℝ, |h| ≤ t/2+δ →
      poly t h - C*exp (-t)* |h|^3 ≤ killed (t+h) := by
  obtain ⟨a,ha,neg⟩ := continuation
  obtain ⟨C,hc,d⟩ := jets_decay 2
  refine ⟨C*exp 2,by positivity,min 1 a,by positivity,?_⟩
  intro t ht h hh
  have cmp : F (t+h) ≤ killed (t+h) := by
    unfold killed
    split
    · exact le_rfl
    · exact neg _ ⟨by linarith [neg_abs_le h,min_le_right (1:ℝ) a],by linarith⟩
  have b (s : ℝ) (hs : |s-t| ≤ |h|) : |K s| ≤ C * exp 2 * exp (-t) := by
    have q : t/2-1 ≤ s := by linarith [(abs_le.mp hs).1,min_le_left (1:ℝ) a]
    have u : |K s| ≤ jets s := le_add_of_nonneg_left (by positivity)
    rw [mul_assoc, ← exp_add]
    exact u.trans ((d s (by linarith)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc.le))
  linarith only [cmp, (abs_le.mp (taylor (by positivity) b)).1]

theorem large_jump {δ : ℝ} (hd : 0 < δ) (ha : δ ≤ 1) (t h : ℝ) (hh : δ ≤ |h|) :
    poly t h ≤ jets t / δ^3 * |h|^3 := by
  have h3 : δ^3 ≤ |h|^3 := pow_le_pow_left₀ hd.le hh _
  have h2 : δ^3 * |h| ≤ |h|^3 := by
    have u := pow_le_pow_left₀ hd.le hh 2
    linarith only [mul_le_mul_of_nonneg_right u (abs_nonneg h),
      mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg δ) (abs_nonneg h))]
  have h1 : δ^3 * |h|^2 ≤ |h|^3 := by
    have u : δ^3 ≤ |h| := by
      linarith only [hh,mul_le_mul_of_nonneg_left ha (sq_nonneg δ),
        mul_le_mul_of_nonneg_left ha hd.le]
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg |h|)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have p : poly t h ≤ |F t| + |G t| * |h| + |J t| * |h|^2 := by
    unfold poly
    apply add_le_add (add_le_add (le_abs_self _) (by rw [← abs_mul]; exact le_abs_self _))
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (J t),abs_nonneg (J t)])
      (sq_nonneg h)
  unfold jets
  linarith only [mul_le_mul_of_nonneg_right p (pow_nonneg hd.le 3),
    mul_le_mul_of_nonneg_left h3 (abs_nonneg (F t)),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (G t)),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (J t)),
    mul_nonneg (abs_nonneg (K t)) (pow_nonneg (abs_nonneg h) 3)]

theorem killed_taylor : ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, ∀ h : ℝ,
    poly t h - C*exp (-t)* |h|^3 ≤ killed (t+h) := by
  obtain ⟨A,ha,δ,hδ,h⟩ := small_jump
  obtain ⟨B,hb,g⟩ := jets_decay 1
  let d := min δ 1
  have hd : 0 < d := by unfold d; positivity
  let C := max A (B/d^3)
  refine ⟨C,ha.trans_le (le_max_left _ _),?_⟩
  intro t ht u
  by_cases h' : |u| ≤ t/2 + δ
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le) (by positivity)) _).trans
        (h t ht u h')
  have hd' : d ≤ |u| := (min_le_left _ _).trans (by linarith)
  have j : jets t / d^3 ≤ C*exp (-t) := by
    have z := g t (by linarith)
    rw [neg_one_mul] at z
    apply (div_le_div_of_nonneg_right z (by positivity : 0 ≤ d^3)).trans
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  have v := (large_jump hd (min_le_right _ _) t u hd').trans
    (mul_le_mul_of_nonneg_right j (pow_nonneg (abs_nonneg u) 3))
  exact (sub_nonpos.mpr v).trans (killed_nonneg _)

#print axioms taylor
#print axioms small_jump
#print axioms large_jump
#print axioms killed_taylor
end AiryODE
