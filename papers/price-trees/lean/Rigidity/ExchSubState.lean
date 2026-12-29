import Rigidity.ExchSubValue

/-! A common chronological sweep evaluates every ancestral ideal. The
cost vector after a prefix depends only on the active part of that prefix. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

variable {T : SplitSet k}

def exchSweep (L : SplitRows k) (p : Prices k) (u : Slot k)
    (C : SplitSet k → Prices k) (A : SplitSet k) :=
  if u ∈ A then exchUpdate L p u (C A) else C A

def exchKnown (T : SplitSet k) (C : SplitSet k → Prices k) :=
  ∀ A B : SplitSet k, (∀ i ∈ T, i ∈ A ↔ i ∈ B) → C A = C B

theorem exchState.zero (hm : lowerOrderMax) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A)
    (ho : ∀ i j, p i < p j → τ i < τ j) :
    exchState L p τ A ∅ 0 := by
  have val (μ : BitColumn k → ℝ) : exchSubValue L p τ A (A \ ∅) 0 μ =
      priceEval p (retainedScore L τ μ A) := by
    simp [exchSubValue,exchPot,exchFront,exchBox]
  obtain ⟨q,hq,_,e,_⟩ := hm hk hc hp ha ho
  exact ⟨fun _ _ => rfl,fun _ hμ => (val _).trans_le (lowerPress_le hμ),q,hq,e.trans_le (val _).symm.le⟩

theorem exchState.last (h : exchState L p τ A univ c) :
    lowerPress L A p = (∑ i ∈ A, exchBase L p i) - ∑ i, c i := by
  have val (μ : BitColumn k → ℝ) (hμ : μ ∈ probVectors (BitColumn k)) :
      exchSubValue L p τ A (A \ univ) c μ = (∑ i ∈ A, exchBase L p i) - ∑ i, c i := by
    have eq : A \ univ = ∅ := by simp
    simp only [eq,exchSubValue,exchPot_last,←sum_mul,hμ.2,one_mul]
    rw [exchEval_restrict,sum_empty,zero_add]
  obtain ⟨μ,hμ,le⟩ := h.witness
  exact le_antisymm (le.trans_eq (val _ hμ)) ((val _ hμ).symm.trans_le (h.upper _ hμ))

theorem exchState.step (h : exchState L p τ A T c)
    (hb : exchOneStep) (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L A) (ho : ∀ i j, splitAncestor L i j → τ i < τ j)
    (ht : exchPrefix τ T) (hu : u ∉ T) (hu' : ∀ i, τ i < τ u → i ∈ T)
    (hm : u ∈ A) :
    exchState L p τ A (insert u T) (exchUpdate L p u c) := by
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
  have h' := fun μ hμ => exchValue_step (μ := μ) hb hk hc ho hs hg hτ (hp.1 u) (h.supp _ hu) hμ
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hn : i ≠ u ∧ i ∉ T := by simpa only [mem_insert,not_or] using hi
    have hi' : i ∉ exchAnc L u := fun he => hn.2 (hu' _ (ho _ _ (exchAnc_mem.mp he)))
    simp only [exchUpdate,exchRun,exchNext,hi',hn.1,↓reduceIte,h.supp _ hn.2]
  · intro μ hμ
    obtain ⟨ν,hν,e⟩ := (h' _ hμ).2
    rw [eq,e]
    exact h.upper _ hν
  obtain ⟨μ,hμ,le⟩ := h.witness
  exact ⟨μ,hμ,by rw [eq]; exact le.trans (h' _ hμ).1⟩

theorem exchState.sweep {C : SplitSet k → Prices k} (h : exchState L p τ A T (C A))
    (hb : exchOneStep) (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L A) (ho : ∀ i j, splitAncestor L i j → τ i < τ j)
    (ht : exchPrefix τ T) (hu : u ∉ T) (hu' : ∀ i, τ i < τ u → i ∈ T) :
    exchState L p τ A (insert u T) (exchSweep L p u C A) := by
  by_cases hm : u ∈ A
  · rw [exchSweep,ite_eq_left hm]
    exact h.step hb hk hc hp ha ho ht hu hu' hm
  have eq : A \ insert u T = A \ T := by
    ext i; simp only [mem_sdiff,mem_insert]; grind
  rw [exchSweep,ite_eq_right hm]
  refine ⟨fun i hi => h.supp _ (fun he => hi (mem_insert_of_mem he)),?_,?_⟩
  · rw [eq]; exact h.upper
  rw [eq]; exact h.witness

theorem exchKnown.sweep {C : SplitSet k → Prices k} (h : exchKnown T C) :
    exchKnown (insert u T) (exchSweep L p u C) := by
  intro A B he
  simp only [exchSweep,h A B (fun i hi => he _ (mem_insert_of_mem hi)),
    he _ (mem_insert_self _ _)]

theorem exchKnown.insert {C : SplitSet k → Prices k} (h : exchKnown T C) (hv : v ∉ T) :
    C (insert v A) = C A := by
  exact h _ _ fun i hi => by simp [show i ≠ v from fun e => hv (e ▸ hi)]

end
end Rigidity
