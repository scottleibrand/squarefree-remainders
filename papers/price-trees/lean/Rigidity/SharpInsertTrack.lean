import Rigidity.SharpInsertState
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem sharp_parent (hd : directSplit L v w) :
    exchL L p w = p v * log 2 := by
  rw [exchL,sum_eq_single v,ite_eq_left hd]
  · exact fun i _ hi => ite_eq_right fun h => hi (directSplit.unique h hd)
  simp

theorem sharp_anc (hd : directSplit L v w) :
    exchAnc L w = insert v (exchAnc L v) := by
  ext i
  simp only [exchAnc_mem,mem_insert]
  exact ⟨lowerOrder_predecessor hd,fun h => h.elim (fun e => e.symm ▸ hd.1)
    (fun a => ⟨lt_trans a.1 hd.1.1,fun j hj =>
      (a.2 j hj).trans (hd.1.2 j (lt_trans hj a.1))⟩)⟩

theorem sharp_parent_zero (h : v.val = 0) :
    exchL L p v = 0 ∧ exchAnc L v = ∅ := by
  have ht (i : Slot k) : ¬ splitAncestor L i v := fun e =>
    (show i.val < v.val from e.1).not_ge (by omega)
  exact ⟨sum_eq_zero fun i _ => ite_eq_right fun h => ht _ h.1,by ext i; simp [ht]⟩

theorem sharp_parent_le (hp : ∀ i, 0 < p i) (hw : ∀ i j, splitAncestor L i j → p i ≤ p j) :
    exchL L p v ≤ p v * log 2 := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos v.val with h|h
  · rw [(sharp_parent_zero h).1]
    exact mul_nonneg (hp _).le hl
  obtain ⟨u,hu⟩ := lowerOrder_parent h L
  rw [sharp_parent hu]
  exact mul_le_mul_of_nonneg_right (hw _ _ hu.1) hl

theorem sharp_parent_congr (h : ∀ i, splitAncestor L i v → p i = q i) :
    exchL L p v = exchL L q v := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hd : directSplit L i v
  · rw [ite_eq_left hd,ite_eq_left hd,h _ hd.1]
  rw [ite_eq_right hd,ite_eq_right hd]

/-- A sequence of price updates, indexed by the processed prefix. -/
inductive SharpTrack (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k)) (A : SplitSet k) :
    SplitSet k → Prices k → Prop where
  | start : SharpTrack L p τ A ∅ 0
  | skip {u : Slot k} {T : SplitSet k} {c : Prices k} (h : SharpTrack L p τ A T c) (hu : u ∉ A) :
      SharpTrack L p τ A (insert u T) c
  | step {u : Slot k} {T : SplitSet k} {c : Prices k} (h : SharpTrack L p τ A T c) (hu : u ∈ A)
      (ht : exchPrefix τ T) (hf : u ∉ T) (he : ∀ i, τ i < τ u → i ∈ T) :
      SharpTrack L p τ A (insert u T) (exchUpdate L p u c)

theorem SharpTrack.exists (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A : SplitSet k) (hn : n ≤ k-1) : ∃ c, SharpTrack L p τ A (lowerPrefix τ n) c := by
  induction n with
  | zero => rw [lowerPrefix_zero]; exact ⟨0,.start⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    let i : Slot k := ⟨n,hn⟩
    rw [show n+1 = i.val + 1 from rfl,lowerPrefix_succ]
    by_cases hu : τ.symm i ∈ A
    · refine ⟨_,hc.step hu ?_ ?_ ?_⟩
      · exact fun a b hab hb => lowerPrefix_mem.mpr
          (lt_trans (show (τ a).val < (τ b).val from hab) (lowerPrefix_mem.mp hb))
      · simp [i]
      intro j hj
      rw [Equiv.apply_symm_apply] at hj
      exact lowerPrefix_mem.mpr hj
    exact ⟨_,hc.skip hu⟩

theorem SharpTrack.state (h : SharpTrack L p τ A T c)
    (hk : 2 ≤ k) (hc : canonicalRows L) (ho : lowerOrder L τ)
    (hq : ∀ i, 0 < q i) (hb : lowerIdeal L B)
    (hp : ∀ i ∈ T, p i = q i) (he : ∀ i ∈ T, i ∈ A ↔ i ∈ B) :
    SharpState L q τ B T c := by
  induction h with
  | start => exact .zero hk hc hb
  | @skip u T c h hu ih =>
    exact (ih (fun i hi => hp i (mem_insert_of_mem hi)) (fun i hi => he i (mem_insert_of_mem hi))).skip
      (mt (he _ (mem_insert_self _ _)).mpr hu)
  | @step u T c h hu ht hf he' ih =>
    have hi := ih (fun i hi => hp i (mem_insert_of_mem hi)) (fun i hi => he i (mem_insert_of_mem hi))
    have hj : exchUpdate L p u c = exchUpdate L q u c := by
      have hh : exchL L p u = exchL L q u := sharp_parent_congr fun i hh =>
        hp i (mem_insert_of_mem (he' _ (ho i u hh)))
      rw [exchUpdate,exchUpdate,hp u (mem_insert_self _ _),hh]
    rw [hj]
    exact hi.step hk hc hq hb ho ht hf he' ((he _ (mem_insert_self _ _)).mp hu)

end
end Rigidity
