import Rigidity.RestrictThreshold
import Rigidity.RestrictThree

/-! Restrict at the exact threshold using the *strictly* earlier stages.
No continuity or attainment is required for the separation supremum. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}

private theorem restrict_pigeon {X : Type} (g : Fin n → X)
    (hn : (j-1)*(k-1) < n) :
    (∃ f : Fin j → Fin n, Function.Injective (g ∘ f)) ∨
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ u v, g (f u) = g (f v) := by
  let T := univ.image g
  by_cases h : j ≤ T.card
  · left
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin j) ≤ Fintype.card T by simpa using h)
    have hex (u) : ∃ a, g a = (e u).val := by
      obtain ⟨a,_,ha⟩ := mem_image.mp (e u).property
      exact ⟨a,ha⟩
    choose f hf using hex
    refine ⟨f,fun a b he => e.injective (Subtype.ext ?_)⟩
    exact (hf a).symm.trans (he.trans (hf b))
  right
  let A (y : X) := univ.filter fun i => g i = y
  have hex : ∃ y ∈ T, k ≤ (A y).card := by
    by_contra! hf
    have he : n = ∑ y ∈ T, (A y).card := by
      apply Eq.trans (show n = (univ : Finset (Fin n)).card by simp)
      exact card_eq_sum_card_fiberwise (f := g) fun _ hi => mem_image_of_mem g hi
    apply hn.not_ge
    calc
      n = _ := he
      _ ≤ ∑ _ ∈ T, (k-1) := sum_le_sum fun y hy => Nat.le_pred_of_lt (hf y hy)
      _ = T.card * (k-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (lt_of_not_ge h))
  obtain ⟨y,_,hy⟩ := hex
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (A y) by simpa using hy)
  have he (u) : g (e u).val = y := (mem_filter.mp (e u).property).2
  exact ⟨fun u => (e u).val,fun _ _ h => e.injective (Subtype.ext h),
    fun u v => (he u).trans (he v).symm⟩

private theorem restrict_one_flag (hj : 2 ≤ j) (hk : 2 ≤ k) (hn : (j-1)*(k-1) < n)
    (F : EntropyFlag n r) (hw : weakEntropy F) {q : Fin (r+1)} (hs : separatesRows (F.V q)) :
    F.time q ≤ separationThreshold j * separationThreshold k := by
  let x := separationThreshold j
  let g (u : Fin n) (i : Fin (r+1)) (v : F.V i) := if x < F.time i then v.val u else 0
  rcases restrict_pigeon g hn with ⟨f,hf⟩|⟨f,hf,hg⟩
  · have dist (u v : Fin j) (ne : u ≠ v) :
        ∃ i, x < F.time i ∧ ∃ t ∈ F.V i, t (f u) ≠ t (f v) := by
      by_contra! h
      apply ne
      apply hf
      funext i t
      unfold Function.comp g
      split
      · rename_i hi; exact h i hi t t.property
      rfl
    let T := univ.filter fun i => x < F.time i
    have hne : T.Nonempty := by
      obtain ⟨i,hi,_⟩ := dist ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let a := T.max' hne
    have ha : x < F.time a := (mem_filter.mp (T.max'_mem hne)).2
    have hsep : separatesRows (restrictSpace f F a) := by
      intro u v ne
      obtain ⟨i,hi,t,ht,he⟩ := dist u v ne
      have hia : i ≤ a := le_max' T i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact ⟨_,Submodule.mem_map_of_mem (F.growing.monotone hia ht),he⟩
    have le := restrict_weak_threshold (x := 1) hj hw hsep (fun i h =>
      ((F.timeRange i).2.not_gt h).elim)
    rw [one_mul] at le
    exact (ha.not_ge le).elim
  · apply restrict_weak_threshold hk hw (restrict_separates hf hs)
    intro i hi
    apply restrict_constant i hk
    intro u v t ht
    have he := congrFun (congrFun (hg u v) i) (⟨t,ht⟩ : F.V i)
    simpa only [g,x,ite_eq_left hi] using he

theorem restriction_bound (hj : 2 ≤ j) (hk : 2 ≤ k) :
    separationThreshold ((j-1)*(k-1)+1) ≤ separationThreshold j * separationThreshold k := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|⟨_,r,F,hf,q,hq,hs⟩
  · exact mul_nonneg (separationThreshold_mem_unit _).1 (separationThreshold_mem_unit _).1
  exact hq.trans (restrict_one_flag hj hk (Nat.lt_succ_self _) F hf hs)

end
end Rigidity
