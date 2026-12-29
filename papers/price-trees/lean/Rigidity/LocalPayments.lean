import Rigidity.BlockClock
import Rigidity.MarginalCredit
import Rigidity.DepthAll

namespace Rigidity
noncomputable section
open Finset

theorem clockRows_clean (R t : ℝ) (u : List Bool) :
    cleanRows (clockRows R t u) ∧ (clockRows R t u).length ≤ 31 := by
  have ha : blockRows (blockType u) ∈ treeLaw := List.getElem_mem _
  obtain ⟨⟨hd,hp⟩,hl⟩ := treeRows_clean ha
  have h : (clockRows R t u).Sublist (blockRows (blockType u)) := List.filter_sublist
  exact ⟨⟨hd.sublist (h.map _),fun _ he => hp _ (h.subset he)⟩,h.length_le.trans hl.le⟩

/-- The value at a path is the mean one-step entropy of the actual
local process. No numerical lower bound is part of this definition. -/
def paidAt (R t : ℝ) (v : List Bool) (m : ℝ) : Prop :=
  (t ≤ blockSigma * blockTime R v ∧ m = 0) ∨
    ∃ u w i, u ++ w = v ∧ blockRoot R t u w ∧ i < (clockRows R t u).length ∧
      ((clockRows R t u).getD i (0,[])).1 = blockCode w ∧
      m = (trieRun (clockRows R t u)).credit i

theorem paidAt_exists {R t : ℝ} (hR : 0 < R) (v : List Bool) (ht : t ≤ blockTime R v) :
    ∃ m, paidAt R t v m := by
  by_cases ho : t ≤ blockSigma * blockTime R v
  · exact ⟨0,.inl ⟨ho,rfl⟩⟩
  obtain ⟨u,w,e,h⟩ := blockRoot_exists hR _ (lt_of_not_ge ho) ht
  obtain ⟨row,hr⟩ := clockRows_target hR u w h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  exact ⟨_,.inr ⟨u,w,i,e,h,hi,by simp [List.getD, List.getElem?_eq_getElem hi,he],rfl⟩⟩

theorem geometricCredit_le_paid {R t m : ℝ} (hR : 0 < R) {v : List Bool}
    (h : paidAt R t v m) : geometricCredit R t v ≤ m := by
  rcases h with ⟨h,rfl⟩|⟨u,w,i,rfl,h,hi,he,rfl⟩
  · exact (geometricCredit_old hR _ h).le
  obtain ⟨hc,hl⟩ := clockRows_clean R t u
  rw [geometricCredit_recent hR _ _ h,← he]
  exact blockCredit_sound hc hl hi

/-- Any finite list of breakpoints admits a common quadrature rule,
exact simultaneously for every potential affine on the open cells
with its right-end slope. The endpoint weights are durations. -/
theorem duration_mesh (grid : List ℝ) {l r : ℝ} (hl : l < r) :
    ∃ (J : Type) (_ : Fintype J) (w z : J → ℝ), (∀ j, 0 < w j) ∧
      (∑ j, w j) = r-l ∧ (∀ j, l < z j ∧ z j ≤ r) ∧
      ∀ A f : ℝ → ℝ, (∀ u v, l ≤ u → u < v → v ≤ r →
        (∀ x ∈ grid, ¬ (u < x ∧ x < v)) → A u - A v = (v-u)*f v) →
        A l - A r = ∑ j, w j * f (z j) := by
  induction grid generalizing l r with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => r-l,fun _ => r,fun _ => sub_pos.mpr hl,
      by simp,fun _ => ⟨hl,le_rfl⟩,?_⟩
    intro A f h
    simpa using h l r le_rfl hl le_rfl (by simp)
  | cons x xs ih =>
    by_cases hx : l < x ∧ x < r
    · obtain ⟨I,fi,a,u,ha,sa,hu,h1⟩ := ih hx.1
      obtain ⟨J,fj,b,v,hb,sb,hv,h2⟩ := ih hx.2
      refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim u v,?_,?_,?_,?_⟩
      · rintro (i|j)
        · exact ha i
        · exact hb j
      · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sa,sb]
        ring
      · rintro (i|j)
        · exact ⟨(hu i).1,(hu i).2.trans hx.2.le⟩
        · exact ⟨hx.1.trans (hv j).1,(hv j).2⟩
      · intro A f h
        have e1 := h1 A f (by
          intro p q hp hq he hg
          apply h p q hp hq (he.trans hx.2.le)
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact fun e => he.not_gt e.2
          · exact hg y hy)
        have e2 := h2 A f (by
          intro p q hp hq he hg
          apply h p q (hx.1.le.trans hp) hq he
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact fun e => hp.not_gt e.1
          · exact hg y hy)
        simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← e1,← e2]
        ring
    · obtain ⟨I,fi,a,u,ha,sa,hu,h1⟩ := ih hl
      refine ⟨I,fi,a,u,ha,sa,hu,?_⟩
      intro A f h
      apply h1
      intro p q hp hq he hg
      apply h p q hp hq he
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact fun e => hx ⟨hp.trans_lt e.1,e.2.trans_le he⟩
      · exact hg y hy

theorem paid_quadrature {J : Type} [Fintype J] {R l r B : ℝ} (hR : 0 < R)
    (p g : List Bool) (hg : g.length = 6) (ht : max B r ≤ blockTime R (p ++ g))
    (grid : List ℝ) (hs : frozenGrid (blockValue g) (blockTime R (p ++ g)) B ⊆ grid)
    (w z m : J → ℝ) (hw : ∀ j, 0 < w j)
    (hm : ∀ j, paidAt R (max B (z j)) (p ++ g) (m j))
    (he : ∀ A f : ℝ → ℝ, (∀ u v, l ≤ u → u < v → v ≤ r →
        (∀ x ∈ grid, ¬ (u < x ∧ x < v)) → A u - A v = (v-u)*f v) →
        A l - A r = ∑ j, w j * f (z j)) :
    frozenArea (blockValue g) (blockTime R (p ++ g)) B l -
    frozenArea (blockValue g) (blockTime R (p ++ g)) B r ≤ ∑ j, w j * m j := by
  have hv := blockValue_lt g
  rw [hg] at hv
  rw [he _ (fun x => geometricCredit R (max B x) (p ++ g)) (by
    intro u v _ huv hvr hgap
    rw [frozenArea_cell (g := blockValue g) hv (blockTime_pos hR _) huv
      (fun x hx => hgap x (hs hx)),geometricCredit_clock hR p g hg
        ((max_le_max_left _ hvr).trans ht)])]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (geometricCredit_le_paid hR (hm j)) (hw j).le

/-- Unbounded depth, including the full cost at the frozen endpoint.
These are entropies of local samplers, prior to gluing their bits. -/
theorem arbitraryDepth {R B t : ℝ} (hR : 0 < R) (p g : List Bool) (hg : g.length = 6)
    (hb : 0 < B) (hs : B ≤ blockTime R (p ++ g)) (ht : freezeRatio*B ≤ t)
    (hu : t < blockTime R (p ++ g)) :
    let s := blockTime R (p ++ g)
    ∃ (J : Type) (_ : Fintype J) (w z m : J → ℝ),
      (∀ j, 0 < w j ∧ t < z j ∧ z j ≤ s) ∧ (∑ j, w j) = s-t ∧
      (∀ j, paidAt R (max B (z j)) (p ++ g) (m j)) ∧
      s - t < ∑ j, w j * m j ∧ (t = freezeRatio*B → s < ∑ j, w j * m j) := by
  let s := blockTime R (p ++ g)
  let grid := frozenGrid (blockValue g) s B
  obtain ⟨J,fi,w,z,hw,hsum,hz,he⟩ := duration_mesh grid hu
  choose m hm using fun j => paidAt_exists hR (p ++ g) (max_le hs (hz j).2)
  refine ⟨J,fi,w,z,m,fun j => ⟨hw j,hz j⟩,hsum,hm,?_⟩
  have hv := blockValue_lt g
  rw [hg] at hv
  have h := paid_quadrature hR p g hg (max_le hs le_rfl) grid (by exact fun _ h => h)
    w z m hw hm he
  have h0 : frozenArea (blockValue g) (blockTime R (p ++ g)) B (blockTime R (p ++ g)) = 0 := by
    simp [frozenArea,max_eq_right hs,div_self (hb.trans_le hs).ne',depthStart hv]
  rw [h0,sub_zero] at h
  refine ⟨(frozen_prefix hv hb hs ht hu).trans_le h,?_⟩
  intro e
  subst t
  exact (frozen_terminal hv hb hs).trans_le h
end
end Rigidity
