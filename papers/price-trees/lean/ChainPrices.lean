import FiniteGraph

/-! Separate an input on successive prices from all the actual tree's
derivatives. A nested family of rooted tests extends to a chronology.
The finite input does not mention the optimizing tree or its flow. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {d K δ : ℝ} {r : Word} {A : Word → ℝ} {V : Finset Word}

def ParentsFirst (l : List Word) :=
  l.Nodup ∧ l.Pairwise (fun i j => ¬ earlier j i)

def OnBranch (r : Word) (q : Word → ℝ) :=
  (∀ i, r <+: i → 0 < q i) ∧ (∀ i, ¬r <+: i → q i = 0)

/-- A chain of finite tests admits a single set of comparison prices.
The chain need not contain all the steps of a chronology. The bound
on weighted pressure is required in any parent-first order. -/
def ChainPrices (d K : ℝ) :=
  ∀ n, ∀ r ∈ nodes n, ∀ C : Set (Finset Word),
    (∀ S ∈ C, S ⊆ cut r (nodes n) ∧ Rooted r S) →
    (∀ S ∈ C, ∀ R ∈ C, S ⊆ R ∨ R ⊆ S) →
    ∃ q, OnBranch r q ∧ q r = 1 ∧ (∑ i ∈ cut r (level n), (q i)^(-d) ≤ K) ∧
      ∀ l : List Word, l.toFinset ∈ C → ParentsFirst l → (surplus q 0 l).1 ≤ 1

/-- Fixed-order support inequality restricted to the chosen branch. -/
def Supports (p : Word → ℝ) :=
  ∀ (Q : Priority p) S, Ancestral S → ∀ r ∈ S, ∀ q, OnBranch r q →
    income Q r S q ≤ (surplus q 0 (branch r (Q.order S))).1

lemma Sorted.parents (H : Growth p) {l} (h : Sorted p l) : ParentsFirst l :=
  ⟨h.1,List.Pairwise.imp (fun e g => (H.strict g).not_ge e) h.2⟩

lemma nested_active (V A r) (t u : ℝ) :
    cut r (active V A t) ⊆ cut r (active V A u) ∨
    cut r (active V A u) ⊆ cut r (active V A t) := by
  have mono (x y : ℝ) (hx : 0 < x) (h : x ≤ y) :
      cut r (active V A y) ⊆ cut r (active V A x) := by
    intro i hi
    obtain ⟨b,c⟩ := mem_cut.mp hi
    obtain ⟨e,_,f⟩ := active_mem.mp b
    exact mem_cut.mpr ⟨active_mem.mpr ⟨e,hx,h.trans_lt f⟩,c⟩
  by_cases x : 0 < t
  · by_cases y : 0 < u
    · exact (le_total t u).symm.imp (mono _ _ y) (mono _ _ x)
    · right; rw [active_empty V A (le_of_not_gt y)]
      intro i hi; simp at hi
  · left; rw [active_empty V A (le_of_not_gt x)]
    intro i hi; simp at hi

theorem ChainPrices.comparisons (C : ChainPrices d K) (H : Growth p)
    (Y : Supports p) : Prices p d K := by
  intro n A a r er
  let L := fun t => cut r (active (nodes n) A t)
  have ok : ∀ S ∈ Set.range L, S ⊆ cut r (nodes n) ∧ Rooted r S := by
    rintro _ ⟨t,rfl⟩
    refine ⟨?_,rooted_cut (a.tree t) r⟩
    intro i hi
    obtain ⟨h,g⟩ := mem_cut.mp hi
    exact mem_cut.mpr ⟨active_sub _ _ _ h,g⟩
  obtain ⟨q,good,_,pack,bound⟩ := C n r er (Set.range L) ok (by
    rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩
    exact nested_active _ _ _ t u)
  refine ⟨q,fun _ hi => good.1 _ (mem_cut.mp hi).2,pack,?_⟩
  intro Q t e
  refine (Y Q _ (a.tree t) r e q good).trans (bound _ ?_ ?_)
  · exact ⟨t, by simp [L]⟩
  · rw [Q.restrict_order]
    exact (Q.sorted _).parents H

#print axioms ChainPrices.comparisons
end
end Ties
