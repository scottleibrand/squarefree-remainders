import AtomPointwise

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {F : ℕ → ℝ → ℝ}

lemma neighborhood_band (zn : 0 ≤ z) (ep : 0 < ε) :
    ∃ a b : ℝ, Set.Icc a b ∈ 𝓝[Set.Ici 0] z ∧ law b - law a < ε := by
  rcases zn.eq_or_lt with e|zp
  · subst z
    obtain ⟨η,yp,s⟩ := right_zero ep
    exact ⟨0,η,Set.Ici_inter_Iic (a:=0) (b:=η) ▸ inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds yp)),by linarith⟩
  obtain ⟨η,yp,s⟩ := thin_band zp ep
  exact ⟨z-η,z+η,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),s⟩

lemma compact_uniform (mono : ∀ N, Monotone (F N))
    (lim : ∀ z, Tendsto (fun N => F N z) atTop (𝓝 (law z))) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, |F N x - law x| ≤ ε := by
  let U (j : ℕ) := {x : ℝ | 0 ≤ x → ∀ N ≥ j, |F N x - law x| ≤ ε}
  have inc : Monotone U := by
    intro i j le _ h nn N ge
    exact h nn N (le.trans ge)
  have cover : Set.Icc 0 1 ⊆ ⋃ j, interior (U j) := by
    intro z hz
    obtain ⟨a,b,near,sm⟩ := neighborhood_band hz.1 (half_pos ep)
    obtain ⟨j,atj⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (lim a) _ (half_pos ep)).and
       (Metric.tendsto_nhds.mp (lim b) _ (half_pos ep)))
    apply Set.mem_iUnion.mpr
    refine ⟨j,mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [mem_nhdsWithin_iff_eventually] at near
    filter_upwards [near] with x h
    intro xn N ge
    obtain ⟨l,r⟩ := atj N ge
    rw [Real.dist_eq,abs_lt] at l r
    obtain ⟨u,v⟩ := h xn
    rw [abs_le]
    constructor <;> linarith only [sm,l,r,mono N u,mono N v,law_mono u,law_mono v]
  have dir : Monotone (fun j => interior (U j)) := fun _ _ le => interior_mono (inc le)
  obtain ⟨J,s⟩ := isCompact_Icc.elim_directed_cover _ (fun _ => isOpen_interior) cover dir.directed_le
  filter_upwards [eventually_ge_atTop J] with N ge
  intro x hx
  exact (interior_subset (s hx) : x ∈ U J) hx.1 N ge

theorem uniform_law (mono : ∀ N, Monotone (F N))
    (lim : ∀ z, Tendsto (fun N => F N z) atTop (𝓝 (law z)))
    (negative : ∀ N, ∀ z < 0, F N z = 0)
    (top : ∀ N, ∀ z ≥ 1, F N z = F N 1) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z : ℝ, |F N z - law z| ≤ ε := by
  filter_upwards [compact_uniform mono lim ep] with N h
  intro z
  by_cases neg : z < 0
  · simpa [negative N z neg,law_neg neg] using ep.le
  by_cases big : 1 ≤ z
  · rw [top _ _ big,law_top big,← law_top (le_refl 1)]
    exact h _ ⟨zero_le_one,le_rfl⟩
  exact h _ ⟨le_of_not_gt neg,(lt_of_not_ge big).le⟩

end
end LocalLaw
