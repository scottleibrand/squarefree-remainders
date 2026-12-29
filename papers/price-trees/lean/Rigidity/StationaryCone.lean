import Rigidity.StationaryInputs
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}


abbrev EdgePotential (X : Type) [MetricSpace X] := Bool → C(X,ℝ)

def varTest (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (d : ℝ)
    (a : EdgePotential X) (u : C(X,ℝ)) (x : X) :=
  ∑ i, exp (a i x - d * log (r i x) + u (T i x) - u x)

def varOpen (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (d : ℝ) : Set (EdgePotential X) :=
  {a | ∃ u : C(X,ℝ), ∀ x, varTest T r d a u x < 1}

omit [CompactSpace X] in
theorem varOpen_convex : Convex ℝ (varOpen T r d) := by
  rintro a ⟨u,hu⟩ b ⟨v,hv⟩ s t hs ht h
  refine ⟨s • u + t • v,fun x => ?_⟩
  calc
    _ ≤ s * varTest T r d a u x + t * varTest T r d b v x := by
      rw [varTest,varTest,varTest,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      simp only [Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      refine le_trans (le_of_eq (congrArg exp ?_)) (convexOn_exp.2
        (Set.mem_univ (a i x - d * log (r i x) + u (T i x) - u x))
        (Set.mem_univ (b i x - d * log (r i x) + v (T i x) - v x)) hs ht h)
      simp only [smul_eq_mul]
      linear_combination d * log (r i x) * h
    _ < 1 := by
      rcases hs.eq_or_lt with e|e
      · subst s
        simp only [zero_add] at h
        simpa [h] using hv x
      linarith [mul_lt_mul_of_pos_left (hu x) e,mul_le_mul_of_nonneg_left (hv x).le ht]

theorem varOpen_open (hr : ∀ i x, 0 < r i x) : IsOpen (varOpen T r d) := by
  let S (u : C(X,ℝ)) := {z : EdgePotential X × X | 1 ≤ varTest T r d z.1 u z.2}
  have hs (u) : IsClosed (S u) := by
    apply isClosed_le continuous_const
    unfold varTest
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun z : EdgePotential X × X => z.1 i z.2) :=
      continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
    exact (((h.sub (continuous_const.mul (((r i).continuous.comp continuous_snd).log
      (fun z => (hr i z.2).ne')))).add
      (u.continuous.comp ((T i).continuous.comp continuous_snd))).sub
      (u.continuous.comp continuous_snd)).rexp
  have he : varOpen T r d = ⋃ u, (Prod.fst '' (S u))ᶜ := by
    ext a
    simp [varOpen,S]
  rw [he]
  exact isOpen_iUnion fun u => (isClosedMap_fst_of_compactSpace _ (hs u)).isOpen_compl

omit [CompactSpace X] in
theorem varOpen_excludes (hr : ∀ i x, 0 < r i x) (h : spectralTest T r d) :
    0 ∉ varOpen T r d := by
  rintro ⟨u,hu⟩
  let f : C(X,ℝ) := ⟨fun x => exp (u x), u.continuous.rexp⟩
  obtain ⟨x,hx⟩ := h.1 f (fun _ => exp_pos _)
  have ht : varTest T r d 0 u x = (∑ i, (r i x)^(-d) * f (T i x)) / f x := by
    rw [varTest,sum_div]
    refine sum_congr rfl fun i _ => ?_
    change exp (0 - _ + _ - _) = _ * exp (u (T i x)) / exp (u x)
    rw [exp_sub,exp_add,rpow_def_of_pos (hr i x),show 0 - d * log (r i x) =
      log (r i x) * -d by ring]
  exact (hu x).not_ge (ht.symm ▸ (one_le_div (show 0 < f x from exp_pos _)).mpr hx)

end
end Rigidity
