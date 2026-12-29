import Rigidity.ConvMass

/-! Delay each vertex once, starting from the largest outstanding index.
The invariant pays incoming edge debts and credits future outgoing transfers. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {w : Fin k → ℝ} {μ : DelayCell k → ℝ}
    {v : Slot k} {h : DelayScores k} {f : Slot k → Slot k → ℝ} {u : ℝ}

def delayNet (h : DelayScores k) (μ : DelayCell k → ℝ) (i : Slot k) :=
  ∑ s, μ s * delayValue h s i

private theorem erase_change (hμ : delayWeights L w μ) (hh : erasureLaws L h)
    (hf : flowValid (directSplit L) f) {x : ℝ}
    (hx : ∑ s, cellDrop L v μ x s * delayValue h s v = ∑ i, f i v)
    (i : Slot k) (hi : i ≠ v) :
    delayNet h μ i + (7/5) * ∑ j, f i j * (if j = v then 1 else 0) ≤
      delayNet h (eraseWeights L v μ x) i := by
  have hsum : (∑ j, f i j * (if j = v then 1 else 0)) = f i v := by simp
  unfold delayNet
  rw [hsum,eraseWeights_eval]
  apply add_le_add le_rfl
  calc 7/5 * f i v
      ≤ (if directSplit L i v then 7/5 else 0) * ∑ j, f j v := by
        split
        · exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => f j v)
            (fun j _ => hf.1 j v) (mem_univ i)) (by norm_num)
        · simp [hf.2 i v ‹_›]
    _ ≤ _ := by
      rw [← hx,mul_sum]
      refine sum_le_sum fun s _ => ?_
      by_cases hd : 0 < cellDrop L v μ x s
      · obtain ⟨hp,hv,he,_⟩ := cellDrop_pos hμ hd
        have hs := hμ.2.2.1 s hp
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hd.le
        by_cases hm : i ∈ s.2
        · have hg := ((hh _ _ hs v hv).1 he).2 i hm hi
          have him : i ∈ s.2.erase v := mem_erase.mpr ⟨hi,hm⟩
          simp only [delayValue,eraseCell,hv,him,hm,ite_true]
          split at hg <;> simp_all only [ite_true,ite_false,zero_mul] <;> linarith
        · have hne : ¬ directSplit L i v := fun h' => hm (hs.2 _ _ h' hv)
          simp [delayValue,hne,eraseCell,hm]
      · have hz := le_antisymm (not_lt.mp hd) (cellDrop_bound hμ v x s).1
        simp [hz]

private def pending (f : Slot k → Slot k → ℝ) (S : Finset (Slot k)) (i : Slot k) :=
  (7/5)* (∑ j ∈ S, f i j) - if i ∈ S then (∑ j, f j i) else 0

private theorem finish_delays (hu : 0 ≤ u) (hh : erasureLaws L h)
    (hf : flowValid (directSplit L) f)
    (S : Finset (Slot k)) (μ : DelayCell k → ℝ) (hμ : delayWeights L w μ)
    (hp : ∀ i, u < delayNet h μ i + pending f S i) :
    ∃ ν, delayWeights L w ν ∧ ∀ i, u < delayNet h ν i := by
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have hj : j ∈ S := max'_mem _ _
    have hm : ∑ i ∈ S, f j i = 0 := by
      exact sum_eq_zero fun i hi => hf.2 j i (fun ha => (show i ≤ j from le_max' _ _ hi).not_gt ha.1.1)
    have hpj := hp j
    rw [pending,hm,ite_eq_left hj] at hpj
    have hab : 0 ≤ ∑ i, f i j := sum_nonneg fun i _ => hf.1 i j
    obtain ⟨x,hx⟩ := cellDrop_value hμ hh j hab (show _ ≤ delayNet h μ j by linarith)
    apply finish_delays hu hh hf (S.erase j) _ (eraseWeights_valid hμ j x)
    intro i
    by_cases h : i = j
    · subst i
      have hm' : ∑ i ∈ S.erase j, f j i = 0 := sum_eq_zero fun i hi =>
        hf.2 j i (fun ha => (show i ≤ j from le_max' _ _ (mem_erase.mp hi).2).not_gt ha.1.1)
      rw [pending,hm',ite_eq_right (notMem_erase j S),mul_zero,sub_zero,add_zero,
          delayNet,eraseWeights_eval]
      have h0 (s : DelayCell k) : delayValue h (eraseCell j s) j = 0 := by
        simp [delayValue,eraseCell]
      simp_rw [h0,zero_sub,mul_neg,sum_neg_distrib]
      rw [hx]
      unfold delayNet at hpj
      linarith
    · have hg := erase_change hμ hh hf hx i h
      have hi := hp i
      have e : (∑ j' ∈ S, f i j') = ∑ j' ∈ S.erase j, f i j' + f i j :=
        (sum_erase_add _ _ hj).symm
      have et : (∑ j', f i j' * (if j' = j then 1 else 0)) = f i j := by simp
      rw [et] at hg
      rw [pending,e] at hi
      simp only [pending,mem_erase, and_iff_right h]
      linarith
  · exact ⟨μ,hμ,fun i => by simpa [pending,not_nonempty_iff_eq_empty.mp hS] using hp i⟩
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hj


private theorem delayPays_of_total (hμ : delayWeights L w μ) (hh : erasureLaws L h)
    (hu : 0 ≤ u) (hp : ∀ i, u < delayNet h μ i) : delayPays μ h u := by
  intro v
  refine ⟨hp v,?_⟩
  rintro I hi ⟨s,hs,hv,hI⟩
  by_cases hy : ∀ t, 0 < μ t → v ∈ t.2 → I t.2 → splitBottom L v t.2
  · have hpos (t : DelayCell k) (h0 : 0 < μ t) (hv' : v ∈ t.2) (ht : I t.2) :
        0 < μ t * delayValue h t v := by
      rw [delayValue,ite_eq_left hv']
      exact mul_pos h0 (sub_pos.mpr (((hh _ _ (hμ.2.2.1 t h0) v hv').1 (hy t h0 hv' ht)).1))
    refine sum_pos' (fun t _ => ?_) ⟨s,mem_univ s,?_⟩
    · split
      · by_cases h0 : 0 < μ t
        · by_cases hv' : v ∈ t.2
          · exact (hpos t h0 hv' ‹_›).le
          simp [delayValue,hv']
        simp [le_antisymm (not_lt.mp h0) (hμ.1 t)]
      · exact le_rfl
    · rw [ite_eq_left hI]
      exact hpos s hs hv hI
  push Not at hy
  obtain ⟨t,h0,hm,hy,hn⟩ := hy
  refine (hu.trans_lt (hp v)).trans_le (sum_le_sum fun q _ => ?_)
  split
  · exact le_rfl
  · rename_i hq
    by_cases hp' : 0 < μ q
    · have hsub : t.2 ⊆ q.2 := (hμ.2.2.2 t h0 q hp').resolve_right (fun h => hq (hi _ _ h hy))
      have hnb : ¬ splitBottom L v q.2 := fun h => hn (fun i hv => h i (hsub hv))
      rw [delayValue,ite_eq_left (hsub hm)]
      exact mul_nonpos_of_nonneg_of_nonpos hp'.le
        (sub_nonpos.mpr ((hh _ _ (hμ.2.2.1 q hp') v (hsub hm)).2 hnb))
    simp [le_antisymm (not_lt.mp hp') (hμ.1 q)]

private def initialMass (w : Fin k → ℝ) (s : DelayCell k) : ℝ :=
  if s.2 = initialSplits s.1 then w s.1 else 0

private theorem initial_valid (L : SplitRows k) (hw : ∀ i, 0 ≤ w i) :
    delayWeights L w (initialMass w) := by
  have eq (s : DelayCell k) (hs : 0 < initialMass w s) : s.2 = initialSplits s.1 := by
    by_contra h
    simp [initialMass,h] at hs
  refine ⟨fun s => ?_,fun i => ?_,fun s hs => ?_,fun s hs t ht => ?_⟩
  · unfold initialMass; split
    · exact hw _
    · exact le_rfl
  · simp [initialMass]
  · rw [eq s hs]
    refine ⟨Subset.refl _, fun i j e hj => ?_⟩
    have hij : i.val < j.val := e.1.1
    exact mem_filter.mpr ⟨mem_univ _,hij.trans (mem_filter.mp hj).2⟩
  · rw [eq s hs,eq t ht]
    rcases le_total s.1.val t.1.val with he | he
    · exact Or.inl fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.trans_le he⟩
    · exact Or.inr fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.trans_le he⟩

private theorem retained_inactive {p : Prices k} {i : Fin k} {g : SplitSet k → Prices k}
    (hg : g ∈ retainedMixture L p i) {A : SplitSet k} {v : Slot k} (hv : v ∉ A) :
    g A v = 0 := by
  apply mem_convexHull_iff.mp hg {f | f A v = 0}
  · rintro _ ⟨π,q,_,_,_,rfl⟩
    simp [retainedScore,hv]
  · intro x hx y hy a b _ _ _
    change x A v = 0 at hx
    change y A v = 0 at hy
    simp [hx,hy]

private theorem initial_net {p : Prices k} {g : Fin k → Prices k}
    (hm : ∀ i, h i ∈ retainedMixture L p i)
    (hg : ∀ i, h i (initialSplits i) = g i) (i : Slot k) :
    delayNet h (initialMass w) i = splitGain w u g i + u := by
  unfold delayNet splitGain splitTime
  rw [Fintype.sum_prod_type]
  have e (j : Fin k) : delayValue h (j,initialSplits j) i =
      g j i - (if i.val < j.val then 1 else 0) := by
    by_cases ha : i ∈ initialSplits j
    · have hi : i.val < j.val := (mem_filter.mp ha).2
      simp [delayValue,ha,hi,hg]
    · have hi : ¬ i.val < j.val := fun he => ha (mem_filter.mpr ⟨mem_univ _,he⟩)
      have hv := retained_inactive (hm j) ha
      rw [hg] at hv
      simp [delayValue,ha,hi,hv]
  simp only [initialMass,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,e,mul_sub,
    mul_ite,mul_one,mul_zero,sum_sub_distrib]
  linarith

theorem delay_of_pricePlan (e : splitErasure k) (hc : canonicalRows L) (hu : 0 < u) (hw : ∀ i, 0 ≤ w i)
    (hp : pricePlan L w u) : delayedSchedule L w u := by
  obtain ⟨p,hp,hpos,g,hg,f,hf,hs⟩ := hp
  obtain ⟨h,hm,he,hh⟩ := e L hc p hp hpos g hg
  have hl (i : Slot k) : u < delayNet h (initialMass w) i + pending f univ i := by
    rw [initial_net hm he (u := u),pending,ite_eq_left (mem_univ i)]
    have hi := hs i
    unfold flowGain at hi
    linarith
  obtain ⟨μ,hμ,hv⟩ := finish_delays hu.le hh hf _ _ (initial_valid L hw) hl
  exact ⟨p,hp,hpos,h,μ,hm,hμ,delayPays_of_total hμ hh hu.le hv⟩

end
end Rigidity
