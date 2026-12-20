import AtomComparison

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma empirical_lower (zp : 0 < z) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, law z - ε < smallRate z X := by
  have pos : 0 < ε/3 := by positivity
  obtain ⟨η,yp,u⟩ := thin_band zp pos
  obtain ⟨L,b⟩ := periodic_window pos yp z
  obtain ⟨D,ge,d⟩ := ((eventually_ge_atTop L).and
    (Metric.tendsto_nhds.mp (hist_limit (z-η)) _ pos)).exists
  rw [Real.dist_eq,abs_lt] at d
  filter_upwards [b D ge] with X h
  linarith only [h.2,d.1,u,law_mono (show z ≤ z+η by linarith)]

theorem law_at_boundary (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v)) : law 0 = v := by
  apply le_antisymm (boundary_lower lim)
  apply le_of_forall_pos_le_add
  intro ε ep
  apply le_of_tendsto (near_limit lim (fun _ => le_rfl) tendsto_const_nhds)
  filter_upwards [empirical_upper (le_refl 0) ep] with X h
  exact h.le

lemma small_neg (X : ℕ) (neg : z < 0) : smallRate z X = 0 := by
  rw [cut_eq]
  refine (Branch.freq_congr (G:=fun _ => False) ?_).trans (Branch.freq_false X)
  intro n _
  exact ⟨fun h => not_le_of_gt (neg.trans_le (count_range 1 n).1) h.2,False.elim⟩

lemma small_mono (X : ℕ) : Monotone (fun z => smallRate z X) := by
  intro z v le
  change smallRate z X ≤ smallRate v X
  rw [cut_eq,cut_eq]
  exact Branch.freq_mono (fun _ _ h => ⟨h.1,h.2.trans le⟩)

lemma small_top (X : ℕ) (big : 1 ≤ z) : smallRate z X = smallRate 1 X := by
  rw [cut_eq,cut_eq]
  apply Branch.freq_congr
  exact fun n _ => ⟨fun h => ⟨h.1,(count_range 1 n).2⟩,fun h => ⟨h.1,h.2.trans big⟩⟩

theorem empirical_limit (z : ℝ) : Tendsto (smallRate z) atTop (𝓝 (law z)) := by
  rcases lt_trichotomy z 0 with neg|rfl|zp
  · rw [law_neg neg]
    exact Tendsto.congr (fun X => (small_neg X neg).symm) tendsto_const_nhds
  · obtain ⟨v,g⟩ := Branch.density_rate
    have lim := (g _ Branch.family_obstruction).1
    rw [law_at_boundary lim]
    exact near_limit lim (fun _ => le_rfl) tendsto_const_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [empirical_lower zp ep,empirical_upper zp.le ep] with X a b
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end LocalLaw
