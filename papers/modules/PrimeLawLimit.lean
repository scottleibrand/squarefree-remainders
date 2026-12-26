import PrimeLawTail

namespace PrimeLaw
open Finset Real Filter PrimeLawStatement ScreenStatement
open scoped Classical Topology
noncomputable section
variable {A B : ℕ}

lemma prod_limit : Tendsto retain atTop (𝓝 (8/π^2)) := by
  simpa only [show retain = DigitLocal.expected from funext prod_eq] using DigitLocal.expected_limit

lemma floor (B : ℕ) : 8/π^2 ≤ retain B := by
  apply le_of_tendsto prod_limit
  filter_upwards [eventually_ge_atTop B] with a h
  have u := (bound a (alarm B)).1
  rw [(finite_error h).1] at u
  exact (div_le_one (retain_pos B)).mp (by linarith)

lemma small : Tendsto (fun B => 1-(8/π^2)/retain B) atTop (𝓝 0) := by
  have p : 0 < 8/π^2 := by positivity
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=8/π^2)).div prod_limit p.ne')
  rwa [div_self p.ne',sub_self] at h

lemma uniform_bound (h : A ≤ B) (E : Event) :
    |model B E - model A E| ≤ 1-(8/π^2)/retain A :=
  (apart h E).trans (sub_le_sub_left (div_le_div_of_nonneg_right (floor B) (retain_pos A).le) _)

lemma cauchy (E : Event) : CauchySeq (fun B => model B E) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨a,f⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds ep))
  refine ⟨a,fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  rcases le_total y x with h|h
  · exact (uniform_bound h E).trans_lt (f y hy)
  rw [abs_sub_comm]
  exact (uniform_bound h E).trans_lt (f x hx)

def μ (E : Event) := Classical.choose (cauchySeq_tendsto_of_complete (cauchy E))

lemma convergence (E : Event) : Tendsto (fun B => model B E) atTop (𝓝 (μ E)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchy E))

lemma tail (A : ℕ) : μ (alarm A) = 1-(8/π^2)/retain A := by
  apply tendsto_nhds_unique (convergence _)
  apply ((tendsto_const_nhds (x:=(1:ℝ))).sub (prod_limit.div_const (retain A))).congr'
  filter_upwards [eventually_ge_atTop A] with B h
  exact (finite_error h).1.symm

theorem distance : optimal μ := by
  intro A
  refine ⟨retain_pos A,absent A,tail A,fun E => ?_⟩
  rw [tail]
  apply le_of_tendsto ((convergence E).sub_const _).abs
  filter_upwards [eventually_ge_atTop A] with B h
  exact uniform_bound h E

theorem vanishing (η : ℝ) (ep : 0 < η) : ∃ A, ∀ B ≥ A, μ (alarm B) ≤ η := by
  obtain ⟨a,f⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds ep))
  exact ⟨a,fun b u => (tail b).trans_le (le_of_lt (f b u))⟩

#print axioms distance
end
end PrimeLaw
