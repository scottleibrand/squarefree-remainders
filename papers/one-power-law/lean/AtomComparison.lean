import AtomContinuity

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A fixed comparison window moves inside the periodic count.
At the endpoint the lower comparison uses only actual obstructions. -/

def cutoff (z : ℝ) (n : ℕ) := Odd n ∧ actual 1 n ≤ z

lemma cut_eq (X : ℕ) (z : ℝ) :
    smallRate z X = Branch.freq X (cutoff z) := small_eq X z

theorem periodic_window (ep : 0 < ε) (yp : 0 < η) (z : ℝ) :
    ∃ L : ℕ, ∀ D ≥ L, ∀ᶠ X : ℕ in atTop,
      smallRate z X ≤ histogram D (z+η) + ε ∧ histogram D (z-η) ≤ smallRate z X + ε := by
  have pos : 0 < η/12 := by positivity
  obtain ⟨L,bd⟩ := approx (by decide : 0 < 1) pos (half_pos ep)
  refine ⟨L,?_⟩
  intro D ge
  let T := (modulus D).totient
  let H := deviate D T 1 (η/12)
  filter_upwards [bd D ge T (common_cycle D),
    Metric.tendsto_nhds.mp (hist_period D (z+η)) _ (half_pos ep),
    Metric.tendsto_nhds.mp (hist_period D (z-η)) _ (half_pos ep)] with X h u v
  rw [Real.dist_eq,abs_lt] at u v
  rw [cut_eq]
  have sm : Branch.freq X H ≤ ε/2 := h
  have join1 : Branch.freq X (cutoff z) ≤
      Branch.freq X (oddSet (below D (z+η))) + Branch.freq X H := by
    apply freq_cover
    rintro n ⟨o,b⟩
    by_cases l : |actual 1 n - model D T 1 n| ≤ 12*(η/12)
    · exact Or.inl ⟨o,show model D T 1 n ≤ z+η by linarith only [b,(abs_le.mp l).1]⟩
    exact Or.inr ⟨o,lt_of_not_ge l⟩
  have join2 : Branch.freq X (oddSet (below D (z-η))) ≤
      Branch.freq X (cutoff z) + Branch.freq X H := by
    apply freq_cover
    rintro n ⟨o,b⟩
    change model D T 1 n ≤ z-η at b
    by_cases l : |actual 1 n - model D T 1 n| ≤ 12*(η/12)
    · exact Or.inl ⟨o,by linarith only [b,(abs_le.mp l).2]⟩
    exact Or.inr ⟨o,lt_of_not_ge l⟩
  constructor <;> linarith only [sm,u,v,join1,join2]

lemma empirical_upper (zn : 0 ≤ z) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, smallRate z X < law z + ε := by
  obtain ⟨η,yp,r⟩ := thin_right zn (half_pos ep)
  obtain ⟨L,b⟩ := periodic_window (half_pos ep) yp z
  filter_upwards [b L le_rfl] with X h
  linarith only [h.1,hist_below L (z+η),r]

lemma boundary_lower (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v)) : law 0 ≤ v := by
  apply le_of_tendsto (hist_limit 0)
  filter_upwards with D
  apply le_of_tendsto_of_tendsto (hist_period D 0) lim
  filter_upwards with X
  apply Branch.freq_mono
  rintro n _ ⟨o,h⟩
  exact ⟨o,by
    by_contra bad
    have hi := miss_one (common_cycle D) bad
    have tp := (common_cycle D).1
    exact not_le_of_gt (lt_of_lt_of_le (by positivity) hi) h⟩

end
end LocalLaw
