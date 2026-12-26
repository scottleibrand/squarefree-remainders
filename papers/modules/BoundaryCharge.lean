import SwapEdges

/-! A boundary estimate for a knapsack on a fixed-size layer.
Charge the *first* unaffordable insertion to its source. Every subsequent
unaffordable insertion can be charged to the target, without repetition.
The weights need only satisfy separation. -/
namespace Boundary
open Finset
open scoped Classical

abbrev Edge := Σ _ : Finset ℕ, ℕ
variable {U s t : Finset ℕ} {a b k n : ℕ} {w : ℕ → ℕ} {x y : Edge}

def cost (w : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, w i
def separated (w : ℕ → ℕ) := ∀ i j : ℕ, j < i → 2*w j ≤ w i
def below (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :=
  (powersetCard k U).filter fun s => cost w s < n
def moves (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) : Finset Edge :=
  (below w U k n).sigma (fun s => U \ s)
def target (x : Edge) := insert x.2 x.1
def crosses (w : ℕ → ℕ) (n : ℕ) (x : Edge) := n ≤ cost w (target x)
def first (w : ℕ → ℕ) (n : ℕ) (x : Edge) :=
  ∀ i : ℕ, i < x.2 → cost w x.1 + w i < n
noncomputable def failed (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :=
  (moves w U k n).filter (crosses w n)
def above (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :=
  (powersetCard k U).filter fun s => n ≤ cost w s

lemma move_mem : x ∈ moves w U k n ↔ x.1 ∈ below w U k n ∧ x.2 ∈ U ∧ x.2 ∉ x.1 := by
  simp only [moves,mem_sigma,mem_sdiff]

lemma target_ok (h : x ∈ moves w U k n) :
    target x ∈ powersetCard (k+1) U ∧ cost w (target x) = cost w x.1+w x.2 := by
  obtain ⟨s,i,ne⟩ := move_mem.mp h
  obtain ⟨inc,len⟩ := mem_powersetCard.mp (mem_filter.mp s).1
  simp only [target,mem_powersetCard,insert_subset_iff,card_insert_of_notMem ne,len,cost,
    sum_insert ne,add_comm (w x.2),i,inc,and_self]

lemma first_le (hx : x ∈ failed w U k n) (fy : first w n y) (eq : x.1 = y.1) :
    y.2 ≤ x.2 := by
  by_contra! lt
  obtain ⟨m,r⟩ := mem_filter.mp hx
  have t := fy x.2 lt
  rw [crosses,(target_ok m).2,eq] at r
  exact t.not_ge r

lemma late_le (sep : separated w) (hx : x ∈ moves w U k n) (hy : y ∈ moves w U k n)
    (late : ¬first w n x) (eq : target x = target y) : x.2 ≤ y.2 := by
  by_contra! lt
  unfold first at late
  push Not at late
  obtain ⟨i,hi,big⟩ := late
  have u := sep _ _ hi
  have v := sep _ _ lt
  have a := (mem_filter.mp (move_mem.mp hy).1).2
  have b := (target_ok hx).2
  rw [eq,(target_ok hy).2] at b
  omega

theorem charge (sep : separated w) (U : Finset ℕ) (k n : ℕ) :
    (failed w U k n).card ≤ (below w U k n).card + (above w U (k+1) n).card := by
  rw [← card_filter_add_card_filter_not (first w n)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun x => x.1)
    · exact fun x h => (move_mem.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    intro x hx y hy e
    obtain ⟨u,a⟩ := mem_filter.mp hx
    obtain ⟨v,b⟩ := mem_filter.mp hy
    exact Sigma.ext e (heq_of_eq (le_antisymm (first_le v a e.symm) (first_le u b e)))
  apply card_le_card_of_injOn target
  · intro x hx
    obtain ⟨m,c⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨(target_ok m).1,c⟩
  intro x hx y hy e
  obtain ⟨u,a⟩ := mem_filter.mp hx
  obtain ⟨v,b⟩ := mem_filter.mp hy
  have m := (mem_filter.mp u).1
  have p := (mem_filter.mp v).1
  have i := le_antisymm (late_le sep m p a e) (late_le sep p m b e.symm)
  refine Sigma.ext ?_ (heq_of_eq i)
  have h := congrArg (fun s => s.erase x.2) e
  change (insert x.2 x.1).erase x.2 = (insert y.2 y.1).erase x.2 at h
  rwa [erase_insert (move_mem.mp m).2.2,i,erase_insert (move_mem.mp p).2.2] at h

#print axioms charge
end Boundary
