import Rigidity.SharpBetaInputs

/-! The unit-target analogue of LowerOrderRoot uses the same root bracket.
The price on a new split is determined on its entire incoming edge,
including the case of a zero increment in the prescribed surplus. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem sharpRoot_bracket (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) (hs : lowerSurplus L A p = if A.card = 0 then 0 else 1)
    (h₁ : ∀ j ∈ A, 1 ≤ p j) :
    ∃ (r : Prices k) (x : ℝ), lowerCone L r ∧ (∀ i ∈ A, r i = p i) ∧
      1 ≤ r v ∧ r v ≤ x ∧ (∀ u, directSplit L u v → x ≤ 50*p u) ∧
      lowerSurplus L (insert v A) r ≤ 1 ∧
      1 ≤ lowerSurplus L (insert v A) r + (x-r v)*(39/1000) := by
  rcases A.eq_empty_or_nonempty with e|hne
  · subst A
    have hn (u) (h : splitAncestor L u v) : False := by
      have hu := hb _ _ h (mem_insert_self ..)
      exact h.1.ne (by simpa using hu)
    obtain ⟨r,hr,hf,he⟩ := hp.extend ha hv hb zero_lt_one (fun u h => (hn u h).elim)
    refine ⟨r,100,hr,hf,he.ge,by rw [he];norm_num,fun u h => (hn u h.1).elim,
      lowerSurplus_first hk hc hr hb he,?_⟩
    have hz := lowerPress_mono hk hc hr ha (subset_insert v ∅)
    have hs' := lowerSurplus_empty L r
    simp only [lowerSurplus,sum_empty,sub_zero] at hs'
    rw [lowerSurplus,sum_insert hv,sum_empty,he]
    linarith
  rw [ite_eq_right (card_pos.mpr hne).ne'] at hs
  have hpos : 0 < v.val := by
    by_contra! h
    obtain ⟨i,hi⟩ := hne
    have hh : v ≠ i := fun e => hv (e.symm ▸ hi)
    apply hv
    apply ha _ _ _ hi
    exact ⟨show v.val < i.val from lt_of_le_of_ne (show v.val ≤ i.val by omega) (fun e => hh (Fin.ext e)),
      fun j hj => False.elim (by have h₀ : j.val < v.val := hj; omega)⟩
  obtain ⟨w,hd⟩ := lowerOrder_parent hpos L
  have hw : w ∈ A := (mem_insert.mp (hb _ _ hd.1 (mem_insert_self ..))).resolve_left hd.1.1.ne
  have hw' := h₁ w hw
  obtain ⟨r,hr,hf,he⟩ := hp.extend ha hv hb (show 0 < 7/5*p w by linarith) (by
    intro u hu
    rcases lowerOrder_predecessor hd hu with rfl|hh
    · exact le_rfl
    linarith [hp.2 _ _ hh,hp.1 u])
  refine ⟨r,50*p w,hr,hf,by linarith,by linarith,
    fun u hh => by rw [hh.unique hd],?_,?_⟩
  · have hh := lowerSurplus_low hk hc hr ha hv hb hd (by rw [hf w hw,he])
    rw [lowerSurplus_congr hf,hs] at hh
    exact hh
  have hh := lowerPress_mono hk hc hr ha (subset_insert v A)
  have hw₀ := (lowerSurplus_congr (L:=L) hf).trans hs
  rw [lowerSurplus] at hw₀
  rw [lowerSurplus,sum_insert hv]
  linarith

theorem sharpRoot (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) (hs : lowerSurplus L A p = if A.card = 0 then 0 else 1)
    (h₁ : ∀ j ∈ A, 1 ≤ p j) :
    ∃ r : Prices k, lowerCone L r ∧ (∀ i ∈ A, r i = p i) ∧
      1 ≤ r v ∧ (∀ u, directSplit L u v → r v ≤ 50*r u) ∧
      lowerSurplus L (insert v A) r = 1 := by
  obtain ⟨r,x,hr,hf,hrv,hx,hbound,hl,hu⟩ := sharpRoot_bracket hk hc hp ha hv hb hs h₁
  let a (t : ℝ) (j : Slot k) := if j = v then t else r j
  have hu' (t) (j) (hj : j ∈ A) : a t j = r j :=
    by simp [a,show j ≠ v from fun e => hv (e ▸ hj)]
  have he (t) : a t v = t := by simp [a]
  let F (t : ℝ) := lowerSurplus L (insert v A) (a t)
  have ha' : Continuous a := by
    refine continuous_pi fun j => ?_
    by_cases e : j = v <;> simp [a,e,continuous_const,continuous_id']
  have hc' : Continuous F := ((lowerPress_continuous _ _).comp ha').sub
    (continuous_finsetSum _ fun j _ => (continuous_apply j).comp ha')
  have hF₁ : F (r v) ≤ 1 := by
    have he' : a (r v) = r := by ext j; by_cases e : j = v <;> simp [a,e]
    unfold F
    rwa [he']
  have hF₂ : 1 ≤ F x := by
    have h := lowerSurplus_progress hk hc hr ha hv hb (hu' x) (by rw [he];exact hx)
    rw [he] at h
    exact hu.trans h
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx hc'.continuousOn ⟨hF₁,hF₂⟩
  obtain ⟨z,hz,hz',hzv⟩ := hr.extend ha hv hb ((hr.1 _).trans_le ht.1)
    (fun u h => (hr.2 _ _ h).trans ht.1)
  refine ⟨z,hz,fun j hj => (hz' _ hj).trans (hf _ hj),
    by rw [hzv]; exact hrv.trans ht.1,?_,?_⟩
  · intro u hd
    have hh := (mem_insert.mp (hb _ _ hd.1 (mem_insert_self ..))).resolve_left hd.1.1.ne
    rw [hzv,hz' u hh,hf u hh]
    exact ht.2.trans (hbound u hd)
  refine (lowerSurplus_congr (p':=a t) ?_).trans ht'
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · rw [he,hzv]
  rw [hu' t j hj,hz' j hj]




end
end Rigidity
