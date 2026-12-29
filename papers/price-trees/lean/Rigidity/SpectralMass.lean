import Rigidity.SpectralPath
import Rigidity.SpectralDual
import Rigidity.SpectralLabels

/-! A strict positive test controls total internal weight on every
finite tree, uniformly in shape and depth. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}
variable {k : ℕ} {L : SplitRows k} {W : Slot k → List Bool}

theorem SpectralLabels.total (h : SpectralLabels L W)
    (m : List Bool → ℝ) (hm : ∀ w, 0 ≤ m w) :
    ∑ i, m (W i) ≤ m [] + ∑ i, ∑ j : Bool, m (W i ++ [j]) := by
  let f := fun y : Slot k × Bool => W y.1 ++ [y.2]
  have hi : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    have g : b :: (W i).reverse = c :: (W j).reverse := by
      simpa [f] using congrArg List.reverse e
    obtain ⟨h₁,h₂⟩ := List.cons.inj g
    exact Prod.ext (h.inj (List.reverse_injective h₂)) h₁
  let S := (univ : Finset (Slot k × Bool)).image f
  have h0 : [] ∉ S := by simp [S,f]
  have hs : univ.image W ⊆ insert [] S := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    generalize he : W i = w
    induction w using List.reverseRecOn with
    | nil => exact mem_insert_self ..
    | append_singleton u b _ =>
      obtain ⟨j,hj⟩ := h.closed i u ⟨[b],he.symm⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨(j,b),mem_univ _,by simp [f,hj]⟩)
  have e := sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => hm w)
  rw [sum_image h.inj.injOn,sum_insert h0] at e
  unfold S at e
  rw [sum_image hi.injOn,Fintype.sum_prod_type] at e
  exact e

theorem spectral_mass_point (hr : ∀ i x, 5/2 ≤ r i x)
    {f : C(X,ℝ)} (h : ∀ x, spectralStep T r s f x ≤ b*f x) (x : X) (w : List Bool) :
    (∑ j : Bool, (spectralPrice T r x (w ++ [j]))^(-s) * f (spectralAt T x (w ++ [j]))) ≤
      b * ((spectralPrice T r x w)^(-s) * f (spectralAt T x w)) := by
  rw [mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h _)
    (rpow_nonneg (spectralPrice_pos T hr _ _).le _))
  rw [spectralStep,mul_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [spectralPrice_step,spectralAt_step,mul_rpow (spectralPrice_pos T hr _ _).le
    (by linarith [hr i (spectralAt T x w)]),mul_assoc]

theorem spectral_mass_internal (hr : ∀ i x, 5/2 ≤ r i x)
    {f : C(X,ℝ)} (hf : ∀ x, 0 < f x) (h : ∀ x, spectralStep T r s f x ≤ b*f x)
    (x : X) (hw : SpectralLabels L W) :
    (1-b)*(∑ i, (spectralPrice T r x (W i))^(-s) * f (spectralAt T x (W i))) ≤ f x := by
  let m := fun w => (spectralPrice T r x w)^(-s) * f (spectralAt T x w)
  have h0 : m [] = f x := by simp [m,spectralPrice,spectralAt]
  have hg := hw.total m (fun w => mul_nonneg (rpow_nonneg
    (spectralPrice_pos T hr x w).le _) (hf _).le)
  rw [h0] at hg
  have ht : (∑ i, ∑ j : Bool, m (W i ++ [j])) ≤ b * ∑ i, m (W i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => spectral_mass_point hr h x (W i)
  change (1-b)*(∑ i, m (W i)) ≤ f x
  linarith


variable [CompactSpace X] [Nonempty X]

theorem spectral_internal_uniform (hr : ∀ i x, 5/2 ≤ r i x)
    (h : spectralDual T r s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {L : SplitRows k} {W : Slot k → List Bool}, SpectralLabels L W →
      ∀ x, ∑ i, (spectralPrice T r x (W i))^(-s) ≤ C := by
  obtain ⟨b,hb,f,hf,he⟩ := spectral_approx hr h
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  refine ⟨f z / ((1-b)*f y),div_pos (hf _) (mul_pos (sub_pos.mpr hb) (hf _)),?_⟩
  intro k L W hw x
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr hb) (hf _)),mul_comm,mul_assoc]
  apply le_trans _ ((spectral_mass_internal hr hf he x hw).trans (hz (Set.mem_univ x)))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hb.le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hy (Set.mem_univ _))
      (rpow_nonneg (spectralPrice_pos T hr _ _).le _)

theorem spectral_shift_down (hr : ∀ i x, 5/2 ≤ r i x) (hu : ∀ i x, r i x ≤ 5)
    (hd : 0 < d) (h : spectralDual T r d < 1) :
    ∃ s : ℝ, 0 < s ∧ s < d ∧ spectralDual T r s < 1 := by
  obtain ⟨b,hb,f,hf,he⟩ := spectral_approx hr h
  have ht : Tendsto (fun u : ℝ => (5:ℝ)^u*b) (𝓝[>] 0) (𝓝 b) := by
    simpa [Pi.mul_def] using (((continuous_const.rpow continuous_id'
      (fun _ => Or.inl (by norm_num : (5:ℝ) ≠ 0))).mul continuous_const :
        Continuous (fun u : ℝ => (5:ℝ)^u*b)).continuousWithinAt (x:=0)
          (s:=Set.Ioi 0)).tendsto
  have he' : ∀ᶠ u : ℝ in 𝓝[>] 0, u < d := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  obtain ⟨u,hy,hu',hpos⟩ := ((ht.eventually (gt_mem_nhds hb)).and
    (he'.and self_mem_nhdsWithin)).exists
  change 0 < u at hpos
  refine ⟨d-u,sub_pos.mpr hu',by linarith,lt_of_le_of_lt (spectral_upper hr hf ?_) hy⟩
  intro x
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (he x) (by positivity : 0 ≤ (5:ℝ)^u))
  unfold spectralStep
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_assoc,show -(d-u) = u + -d by ring,
    rpow_add (by linarith [hr i x] : 0 < r i x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by linarith [hr i x]) (hu _ _) hpos.le)
    (rpow_nonneg (by linarith [hr i x]) _)) (hf _).le

end
end Rigidity
