import Rigidity.SharpBetaInputs
import Rigidity.SharpLoad

/-! A common Bellman sweep can both witness the value at sorted prices and
bound it from below at arbitrary positive prices. Ties follow ancestry. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem sharp_sort (h : ∀ i j, splitAncestor L i j → p i ≤ p j) :
    ∃ τ : Equiv.Perm (Slot k), lowerOrder L τ ∧ ∀ i j, p i < p j → τ i < τ j := by
  let key (i : Slot k) := toLex (p i,i)
  have hi : Function.Injective key := fun i j h => congrArg (fun a => (ofLex a).2) h
  let s := univ.image key
  have hc : s.card = k-1 := by simp [s,card_image_of_injective _ hi]
  have h (i : Slot k) : ∃ j, key j = s.orderEmbOfFin hc i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (s.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose v hv using h
  have hinj : Function.Injective v := fun i j h' =>
    (s.orderEmbOfFin hc).injective (by rw [←hv,←hv,h'])
  let e := Equiv.ofBijective v ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hm (i j : Slot k) (hij : key i < key j) : e.symm i < e.symm j := by
    rw [← (s.orderEmbOfFin hc).lt_iff_lt,←hv,←hv]
    change key (e (e.symm i)) < key (e (e.symm j))
    simpa using hij
  refine ⟨e.symm,fun i j hij => hm i j ?_,fun i j hij => hm i j ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr ((h i j hij).lt_or_eq.imp_right (fun he => ⟨he,hij.1⟩))
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)

theorem sharp_max (hk : 2 ≤ k) (hc : canonicalRows L) (ha : lowerIdeal L A)
    (ht : ∀ i j, p i < p j → τ i < τ j) :
    ∃ q ∈ probVectors (BitColumn k), lowerPress L A p = priceEval p (retainedScore L τ q A) := by
  obtain ⟨π,hπ,hA⟩ := ha.prefix
  have hcard : A.card ≤ k-1 := by simpa using card_le_univ A
  let i : Fin k := ⟨A.card, by omega⟩
  let M := permuteRows L π.symm
  let r := p ∘ π.symm
  let σ := π.symm.trans τ
  have he : lowerImage π A = initialSplits i := lowerImage_eq hA
  have hm : canonicalRows M := hπ.relabel hc
  have hs (u v) (h : r u < r v) : σ u < σ v := ht _ _ h
  obtain ⟨q,hq,eq⟩ := lowerOrder_initial (L:=M) (i:=i) r hs
  refine ⟨q,hq.1,?_⟩
  rw [← lowerImage_press (π:=π),←lowerImage_price (π:=π),he,lowerPress_initial hm,
    retainedScore_initial]
  exact eq.symm

structure SharpState (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A T : SplitSet k) (c : Prices k) : Prop where
  supp : ∀ i ∉ T, c i = 0
  upper : ∀ μ ∈ probVectors (BitColumn k), exchSubValue L p τ A (A \ T) c μ ≤ lowerPress L A p
  witness : (∀ i j, p i < p j → τ i < τ j) →
    ∃ μ ∈ probVectors (BitColumn k), lowerPress L A p ≤ exchSubValue L p τ A (A \ T) c μ

theorem SharpState.zero (hk : 2 ≤ k) (hc : canonicalRows L) (ha : lowerIdeal L A) :
    SharpState L p τ A ∅ 0 := by
  have val (μ : BitColumn k → ℝ) : exchSubValue L p τ A (A \ ∅) 0 μ =
      priceEval p (retainedScore L τ μ A) := by
    simp [exchSubValue,exchPot,exchFront,exchBox]
  refine ⟨fun _ _ => rfl,fun _ hμ => (val _).trans_le (lowerPress_le hμ),fun h => ?_⟩
  obtain ⟨q,hq,e⟩ := sharp_max hk hc ha h
  exact ⟨q,hq,e.trans_le (val _).symm.le⟩

theorem SharpState.step (h : SharpState L p τ A T c)
    (hk : 2 ≤ k) (hc : canonicalRows L) (hp : ∀ i, 0 < p i)
    (ha : lowerIdeal L A) (ho : ∀ i j, splitAncestor L i j → τ i < τ j)
    (ht : exchPrefix τ T) (hu : u ∉ T) (hu' : ∀ i, τ i < τ u → i ∈ T)
    (hm : u ∈ A) :
    SharpState L p τ A (insert u T) (exchUpdate L p u c) := by
  have hs : exchSubStage L A (A \ T) u := by
    refine ⟨ha,sdiff_subset,mem_sdiff.mpr ⟨hm,hu⟩,?_,?_⟩
    · intro i e hi
      exact (mem_sdiff.mp hi).2 (hu' _ (ho _ _ e))
    exact fun i hi he => mem_sdiff.mpr ⟨hi,fun e => hu (ht _ _ (ho _ _ he) e)⟩
  have hg : ∀ i ∈ A \ T, ∀ j ∈ A, τ i < τ j → j ∈ A \ T :=
    fun _ hi _ hj e => mem_sdiff.mpr ⟨hj,fun g => (mem_sdiff.mp hi).2 (ht _ _ e g)⟩
  have hτ : ∀ i ∈ A \ T, τ u ≤ τ i :=
    fun i hi => le_of_not_gt (fun e => (mem_sdiff.mp hi).2 (hu' _ e))
  have eq : A \ insert u T = (A \ T).erase u := by
    ext i; simp only [mem_sdiff,mem_insert,mem_erase]; tauto
  have h' := fun μ hμ => exchValue_step (μ := μ) exchOneStep_proof hk hc ho hs hg hτ (hp u) (h.supp _ hu) hμ
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hn : i ≠ u ∧ i ∉ T := by simpa only [mem_insert,not_or] using hi
    have hi' : i ∉ exchAnc L u := fun he => hn.2 (hu' _ (ho _ _ (exchAnc_mem.mp he)))
    simp only [exchUpdate,exchRun,exchNext,hi',hn.1,↓reduceIte,h.supp _ hn.2]
  · intro μ hμ
    obtain ⟨ν,hν,e⟩ := (h' _ hμ).2
    rw [eq,e]
    exact h.upper _ hν
  intro ht'
  obtain ⟨μ,hμ,le⟩ := h.witness ht'
  exact ⟨μ,hμ,by rw [eq]; exact le.trans (h' _ hμ).1⟩

theorem SharpState.skip (h : SharpState L p τ A T c) (hm : u ∉ A) :
    SharpState L p τ A (insert u T) c := by
  have eq : A \ insert u T = A \ T := by ext i; simp only [mem_sdiff,mem_insert]; grind
  refine ⟨fun i hi => h.supp _ (fun he => hi (mem_insert_of_mem he)),?_,?_⟩
  · rw [eq]; exact h.upper
  rw [eq]; exact h.witness

end
end Rigidity
