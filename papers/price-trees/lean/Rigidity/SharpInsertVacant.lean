import Rigidity.SharpInsertRatio
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem SharpTrack.entry (h : SharpTrack L p τ A T c) (hv : v ∈ T) (ha : v ∈ A)
    (he : ∀ i ∈ A, ¬ splitAncestor L v i) :
    c v = exchG (p v) (exchL L p v) 0 := by
  induction h with
  | start => simp at hv
  | @skip i T c h hi ih =>
    exact ih ((mem_insert.mp hv).resolve_left fun e => hi (e ▸ ha))
  | @step i T c h hi _ _ _ ih =>
    by_cases e : v = i
    · subst i
      simp only [exchUpdate,exchRun,exchNext,exchAnc_irrefl,↓reduceIte]
    simp only [exchUpdate,exchRun,exchNext,exchAnc_mem,he i hi,e,↓reduceIte]
    exact ih ((mem_insert.mp hv).resolve_left e)

theorem SharpFrame.adv_vacant (f : SharpFrame L p τ A w c)
    (hd : directSplit L v w) (he : ∀ i ∈ A, ¬ splitAncestor L v i) (hs : B ⊆ A) :
    sharpAdv L p B c w x ≤ p v * log 2 - exchG (p v) (exchL L p v) 0 := by
  have hv := (mem_insert.mp (f.join _ _ hd.1 (mem_insert_self _ _))).resolve_left hd.1.1.ne
  have ht : v ∈ sharpBefore τ w := sharpBefore_mem.mpr (f.order _ _ hd.1)
  have hb : exchBoth L B v x := exchBoth_iff.mpr fun i hi e => (he _ (hs hi) e).elim
  rw [sharpAdv,sharp_parent hd,sharp_anc hd,sum_insert exchAnc_irrefl,exchBox,ite_eq_left hb,
    f.track.entry ht hv he]
  refine sub_le_sub_left (le_add_of_nonneg_right (sum_nonneg fun i _ => ?_)) _
  exact ite_nonneg ((f.track.nonneg f.pos f.weak) _) le_rfl

theorem SharpFrame.adv_vacant_root (f : SharpFrame L p τ A w c)
    (hd : directSplit L v w) (he : ∀ i ∈ A, ¬ splitAncestor L v i) (hv : v.val = 0)
    (hs : B ⊆ A) : sharpAdv L p B c w x ≤ (log 3 - log 2) * p v := by
  refine (f.adv_vacant hd he hs).trans_eq ?_
  rw [(sharp_parent_zero hv).1,exchG,pressD,sub_zero,zero_div,exp_zero,
    show (2:ℝ)+1=3 by norm_num]
  ring

theorem SharpSeries.vacant (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hd : directSplit L v w) (he : ∀ i ∈ sharpBefore τ w, ¬ splitAncestor L v i)
    (hv : v.val = 0) : p w ≤ SharpBeta.ratio * p v := by
  obtain ⟨σ,c,f⟩ := h.frame hk hc hd
  by_contra! e
  have ht := mul_lt_mul_of_pos_right e sharpQ_pos
  rw [mul_right_comm,sharpRatio_mul] at ht
  exact ne_of_lt (f.gain_pos fun _ => sharpGain_pos (f.pos _)
    ((f.adv_vacant_root hd he hv sdiff_subset).trans_lt ht)) (h.before hd).2.2.symm

theorem sharp_vacant (ha : lowerIdeal L A) (he : ∀ i ∈ A, ¬directSplit L v i) :
    ∀ i ∈ A, ¬ splitAncestor L v i := by
  intro j hj h
  obtain ⟨u,hu,hm⟩ := (A.filter (splitAncestor L v)).exists_min_image id
    ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  refine he u hu ⟨hh,?_⟩
  rintro ⟨i,hi,hi'⟩
  exact hi'.1.not_ge (hm i (mem_filter.mpr ⟨ha _ _ hi' hu,hi⟩))

theorem sharp_first_vacant (hc : canonicalRows L) (ho : lowerOrder L τ)
    (hd : directSplit L v w) (hu : directSplit L v u) (ht : τ u < τ w) :
    ∀ i ∈ sharpBefore τ u, ¬ splitAncestor L v i := by
  refine sharp_vacant (lowerPrefix_ideal ho _) ?_
  intro i hi hh
  have hi' := sharpBefore_mem.mp hi
  have hn : u ≠ w := fun e => ht.ne (congrArg τ e)
  have hn' : i ≠ w := fun e => (hi'.trans ht).ne (congrArg τ e)
  have hn'' : i ≠ u := fun e => hi'.ne (congrArg τ e)
  have ha : L.bit (L.left u) v ≠ L.bit (L.left w) v := fun e =>
    hu.2 ⟨_,hd.1,directSplit.same_side hc hd hu.1 e hn⟩
  have hb : L.bit (L.left i) v ≠ L.bit (L.left w) v := fun e =>
    hh.2 ⟨_,hd.1,directSplit.same_side hc hd hh.1 e hn'⟩
  have h' : L.bit (L.left i) v = L.bit (L.left u) v := by
    cases hx : L.bit (L.left i) v <;> cases hy : L.bit (L.left u) v <;>
      cases hz : L.bit (L.left w) v <;> simp_all
  exact hh.2 ⟨_,hu.1,directSplit.same_side hc hu hh.1 h' hn''⟩

end
end Rigidity
