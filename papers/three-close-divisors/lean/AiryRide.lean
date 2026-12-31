import AiryBand

/-! Compose the reflected steps and compare the two extremes of the route
with scaled endpoint indicators. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace AiryODE

theorem pair_nn {ρ : Measure ℝ} {f : ℝ → ℝ} (p : ∀ x, 0 ≤ f x)
    {v : Space ρ} (hv : Nonneg v) : 0 ≤ pair f v := by
  apply integral_nonneg_of_ae
  filter_upwards [hv] with x h
  exact mul_nonneg (p x) h

namespace Band
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {h l b A M α τ K C : ℝ} (I J : Band)

theorem ride (hh : 0 < h) (hk : 0 < K) (hc : 0 < C)
    (m : ℕ) (hm : 0 < m) (time : m*h^2 ≤ τ+1)
    (j : ℕ → Step ρ μ l b A M)
    (step : ∀ i < m, ∀ v : Space ρ, Nonneg v →
      exp (-C*h^2) * pair ((I.line J m (i+1)).form h K) v ≤
        pair ((I.line J m i).form h K) ((j (m-1-i)).op hh v))
    (v : Space ρ) (hv : Nonneg v) :
    exp (-C*(τ+1)) * pair (J.form h K) v ≤ pair (I.form h K) (product j hh m v) := by
  have f (k : ℕ) (hk' : k ≤ m) :
      exp (-C*(k*h^2))*pair (J.form h K) v ≤
        pair ((I.line J m (m-k)).form h K) (product j hh k v) := by
    induction k with
    | zero =>
      rw [Nat.sub_zero,I.right J hm,Nat.cast_zero,zero_mul,mul_zero,exp_zero,one_mul];exact le_rfl
    | succ k ih =>
      let i := m-(k+1)
      have a : i < m := by unfold i;omega
      have b : i+1 = m-k := by unfold i;omega
      have c : m-1-i = k := by unfold i;omega
      have q := step i a _ (product_pos j hh k hv)
      rw [c,b] at q
      refine le_trans ?_ q
      rw [Nat.cast_succ,show -C*((k+1:ℝ)*h^2) = -C*h^2+-C*(k*h^2) by ring,
        exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk')) (exp_pos _).le
  have w := f m le_rfl
  rw [Nat.sub_self,I.left J] at w
  exact (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left time (by linarith)))
    (pair_nn (J.form_nn hk h) hv)).trans w

theorem uniform_ride (ht : 0 < τ) (hb : 0 < b) (hp : 0 < α)
    (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ K c δ : ℝ, 0 < K ∧ 0 < c ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_ : h ≤ δ)
      (m : ℕ), τ ≤ m*h^2 → m*h^2 ≤ τ+1 →
      ∀ j : ℕ → Step ρ μ l b A M, (∀ i < m, α ≤ (j i).a) →
      ∀ v : Space ρ, Nonneg v →
      c * pair (J.form h K) v ≤ pair (I.form h K) (product j hh m v) := by
  obtain ⟨K,C,δ,hk,hc,hδ,f⟩ := I.uniform_motion (Ω := Ω) (l := l) J ht hb hp ha hm
  refine ⟨K,exp (-C*(τ+1)),δ,hk,exp_pos _,hδ,?_⟩
  intro ρ μ inst inst' inst'' grid h hh hu m lo hi j low v hv
  have mp : 0 < m := Nat.pos_of_ne_zero (by
    intro e;rw [e,Nat.cast_zero,zero_mul] at lo;linarith)
  exact I.ride J hh hk hc m mp hi j
    (fun i h => f grid hh hu m lo i h _ (low (m-1-i) (by omega))) v hv

#print axioms ride
#print axioms uniform_ride
end Band
end AiryODE

namespace AiryODE.Region
variable (I : Region)

def smallBand : Band where
  c := (I.lo+I.hi)/2
  w := (I.hi-I.lo)/2
  pos := by linarith [I.gap]
  safe := by linarith [I.pos]

def largeBand : Band where
  c := I.R
  w := I.R
  pos := I.Rp
  safe := le_rfl

theorem small_support {x : ℝ} (hx : |I.smallBand.coord x| < 1) : x ∈ I.set := by
  apply I.inside
  have u := I.smallBand.strict hx
  simp only [Band.height,smallBand] at u
  exact ⟨by linarith [u.1],by linarith [u.2]⟩

theorem large_floor {a K x : ℝ} (ha : 0 < a) (lower : ∀ y ∈ I.set, a ≤ y)
    (hk : 0 < K) (hx : x ∈ I.set) :
    a/I.R ≤ bump K (I.largeBand.coord x) := by
  let t := I.largeBand.coord x
  have xt : 1+t = x/I.R := by unfold t Band.coord largeBand;simp only;field_simp [I.Rp.ne']; ring
  have tp : t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (I.outside hx).2.le) I.Rp.le
  have qt : a/I.R ≤ 1+t := xt.symm ▸ div_le_div_of_nonneg_right (lower x hx) I.Rp.le
  have pt : -1 ≤ t := by linarith [div_pos ha I.Rp]
  refine qt.trans (le_trans ?_ (room_bump hk _))
  change 1+t ≤ 1-t^2
  nlinarith

variable {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] {h K a : ℝ}

theorem small_pair (hh : 0 < h) (hk : 0 < K) (v : Space ρ) (hv : Nonneg v) :
    pair (I.smallBand.form h K) v ≤ (1+K)*⟪I.vec ρ hh,v⟫ := by
  rw [pair,inner_eq,← integral_const_mul]
  apply integral_mono_ae ((I.smallBand.form_mem hh hk).integrable_mul (Lp.memLp v))
    (((Lp.memLp (I.vec ρ hh)).integrable_mul (Lp.memLp v)).const_mul _)
  filter_upwards [I.vec_ae (ρ := ρ) hh,I.positive ρ hh,hv] with x e p q
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ q
  rcases lt_or_ge |I.smallBand.coord (h*x)| 1 with hy|hy
  · rw [e,indicator_of_mem (show x ∈ I.scaled h from I.small_support hy),mul_comm (1+K)]
    exact (le_abs_self _).trans (I.smallBand.form_bdd hk h x)
  · rw [I.smallBand.form_out hy K]
    exact mul_nonneg (by positivity) p

theorem large_pair (ha : 0 < a) (lower : ∀ x ∈ I.set, a ≤ x)
    (hh : 0 < h) (hk : 0 < K) (v : Space ρ) (hv : Nonneg v) :
    a/I.R * ⟪I.vec ρ hh,v⟫ ≤ pair (I.largeBand.form h K) v := by
  rw [pair,inner_eq,← integral_const_mul]
  apply integral_mono_ae (((Lp.memLp (I.vec ρ hh)).integrable_mul (Lp.memLp v)).const_mul _)
    ((I.largeBand.form_mem hh hk).integrable_mul (Lp.memLp v))
  filter_upwards [I.vec_ae (ρ := ρ) hh,hv] with x e q
  simp only [Pi.mul_apply]
  rw [← mul_assoc,e]
  apply mul_le_mul_of_nonneg_right _ q
  by_cases hy : x ∈ I.scaled h
  · rw [indicator_of_mem hy,mul_comm (a/I.R)]
    exact mul_le_mul_of_nonneg_left (I.large_floor ha lower hk (show h*x ∈ I.set from hy))
      (sqrt_nonneg _)
  · rw [indicator_of_notMem hy,mul_zero]
    exact I.largeBand.form_nn hk _ _

#print axioms small_pair
#print axioms large_pair
end AiryODE.Region

namespace AiryODE.Region
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α τ : ℝ} (I J : Region)

theorem transport (away : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ J.set, a ≤ x)
    (ht : 0 < τ) (hb : 0 < b) (hp : 0 < α) (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_ : h ≤ δ)
      (m : ℕ), τ ≤ m*h^2 → m*h^2 ≤ τ+1 →
      ∀ j : ℕ → Step ρ μ l b A M, (∀ i < m, α ≤ (j i).a) →
      ∀ v : Space ρ, Nonneg v →
      c * ⟪J.vec ρ hh,v⟫ ≤ ⟪I.vec ρ hh,product j hh m v⟫ := by
  obtain ⟨a,ap,y⟩ := away
  obtain ⟨K,c,δ,hk,hc,hδ,f⟩ := I.smallBand.uniform_ride (Ω := Ω) (l := l)
    J.largeBand ht hb hp ha hm
  have rp := J.Rp
  refine ⟨c*(a/J.R)/(1+K),δ,by positivity,hδ,?_⟩
  intro ρ μ inst inst' inst'' grid h hh hu m lo hi j low v hv
  rw [div_mul_eq_mul_div,mul_assoc,div_le_iff₀' (by positivity : 0 < 1+K)]
  exact (mul_le_mul_of_nonneg_left (J.large_pair ap y hh hk v hv) hc.le).trans
    ((f grid hh hu m lo hi j low v hv).trans (I.small_pair hh hk _ (product_pos j hh m hv)))

#print axioms transport
end AiryODE.Region
