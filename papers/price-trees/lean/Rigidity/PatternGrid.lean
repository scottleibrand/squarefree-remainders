import Rigidity.PairInputs
import Mathlib.Tactic.Ring

/-! The integer correction grid from tree-transfer.tex.
At edge i (numbered from 1), use Nᵢ anchors in [5iNᵢ,(5i+1)Nᵢ).
All sign choices stay in the full window [(5i−1)Nᵢ,(5i+2)Nᵢ].
An unordered pattern plus one bit per window recovers its source. -/
namespace Rigidity
open Finset
open scoped Classical

variable {d k : ℕ}

def gridBase (N : Fin d → ℕ) (i : Fin d) : ℕ := 5 * (i.val+1) * N i

def gridWindow (N : Fin d → ℕ) (i : Fin d) : Finset ℕ :=
  Icc (gridBase N i - N i) (gridBase N i + 2 * N i)

def gridWindows (N : Fin d → ℕ) : Finset ℕ := univ.biUnion (gridWindow N)

def gridDisjoint (N : Fin d → ℕ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (gridWindow N i) (gridWindow N j)

def activeBox (N : Fin d → ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ i, -(N i : ℤ) ≤ x i ∧ x i ≤ N i ∧ x i ≠ 0

/-- The sign convention is the old right sum minus the old left sum. -/
def representsGrid (L : SplitRows k) (B : Finset ℕ) (x : Fin (k-1) → ℤ) : Prop :=
  ∃ U : Fin k → Finset ℕ, (∀ u, U u ⊆ B) ∧
    ∀ i, x i = (↑(∑ n ∈ U (L.right i), n) : ℤ) - ↑(∑ n ∈ U (L.left i), n)

abbrev GridSource (d : ℕ) := (Fin d → ℤ) × (Fin d → ℕ)

def correctionGrid (N : Fin d → ℕ) (X : Finset (Fin d → ℤ)) : Finset (GridSource d) :=
  X ×ˢ Fintype.piFinset (fun i => Ico (gridBase N i) (gridBase N i + N i))

def gridPick (p : GridSource d) (ib : Fin d × Bool) : ℕ :=
  if ib.2 then p.2 ib.1 else ((p.2 ib.1 : ℤ) + p.1 ib.1).toNat

def gridPattern (p : GridSource d) : Finset ℕ := univ.image (gridPick p)

def gridPatterns (N : Fin d → ℕ) (X : Finset (Fin d → ℤ)) : Finset (Finset ℕ) :=
  (correctionGrid N X).image gridPattern

theorem gridBase_bounds (N : Fin d → ℕ) (i : Fin d) :
    5 * N i ≤ gridBase N i ∧ gridBase N i ≤ 5 * d * N i := by
  unfold gridBase
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

theorem correctionGrid_card (N : Fin d → ℕ) (X : Finset (Fin d → ℤ)) :
    (correctionGrid N X).card = X.card * ∏ i, N i := by
  simp [correctionGrid, Fintype.card_piFinset, Nat.card_Ico]

variable {N : Fin d → ℕ} {X : Finset (Fin d → ℤ)} {p q : GridSource d}

private theorem grid_bounds (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X)
    (i : Fin d) :
    gridPick p (i,true) ∈ gridWindow N i ∧ gridPick p (i,false) ∈ gridWindow N i ∧
    (gridPick p (i,false) : ℤ) = ↑(gridPick p (i,true)) + p.1 i ∧
    gridPick p (i,true) ≠ gridPick p (i,false) := by
  obtain ⟨hx',ha⟩ := mem_product.mp hp
  obtain ⟨hl,hu,hne⟩ := hx _ hx' i
  obtain ⟨hl',hu'⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp ha i)
  have hb := (gridBase_bounds N i).1
  simp only [gridPick,gridWindow,mem_Icc,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem gridPick_mem (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X)
    (i : Fin d) (b : Bool) : gridPick p (i,b) ∈ gridWindow N i := by
  cases b
  · exact (grid_bounds hx hp i).2.1
  · exact (grid_bounds hx hp i).1

private theorem recover_index (hd : gridDisjoint N)
    (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X) (hq : q ∈ correctionGrid N X)
    {i j : Fin d} {b c : Bool} (he : gridPick p (i,b) = gridPick q (j,c)) : i = j := by
  by_contra h
  exact disjoint_left.mp (hd i j h) (gridPick_mem hx hp i b) (he.symm ▸ gridPick_mem hx hq j c)

theorem gridPick_injective (hd : gridDisjoint N)
    (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X) :
    Function.Injective (gridPick p) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hi := recover_index hd hx hp hp he
  subst j
  have hu := (grid_bounds hx hp i).2.2.2
  cases b <;> cases c
  · rfl
  · exact (hu he.symm).elim
  · exact (hu he).elim
  · rfl

theorem gridPattern_subset (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X) :
    gridPattern p ⊆ gridWindows N := by
  intro n hn
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hn
  exact mem_biUnion.mpr ⟨i,mem_univ _,gridPick_mem hx hp i b⟩

private def gridOrientation (p : GridSource d) (i : Fin d) : Bool :=
  decide (gridPick p (i,true) < gridPick p (i,false))

private theorem grid_either (hd : gridDisjoint N) (hx : ∀ x ∈ X, activeBox N x)
    (hp : p ∈ correctionGrid N X) (hq : q ∈ correctionGrid N X)
    (he : gridPattern p = gridPattern q) (i : Fin d) (b : Bool) :
    gridPick p (i,b) = gridPick q (i,true) ∨ gridPick p (i,b) = gridPick q (i,false) := by
  have hm : gridPick p (i,b) ∈ gridPattern q :=
    he ▸ mem_image_of_mem (gridPick p) (mem_univ (i,b))
  obtain ⟨⟨j,c⟩,_,hh⟩ := mem_image.mp hm
  have h := recover_index hd hx hq hp hh
  subst j
  cases c
  · exact Or.inr hh.symm
  · exact Or.inl hh.symm

private theorem grid_recover (hd : gridDisjoint N) (hx : ∀ x ∈ X, activeBox N x)
    (hp : p ∈ correctionGrid N X) (hq : q ∈ correctionGrid N X)
    (he : gridPattern p = gridPattern q) (ho : gridOrientation p = gridOrientation q) :
    p = q := by
  have hu (i : Fin d) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    have h1 := grid_either hd hx hp hq he i true
    have h2 := grid_either hd hx hp hq he i false
    obtain ⟨hp1,hp2⟩ := (grid_bounds hx hp i).2.2
    obtain ⟨hq1,hq2⟩ := (grid_bounds hx hq i).2.2
    have hs : gridPick p (i,true) < gridPick p (i,false) ↔
        gridPick q (i,true) < gridPick q (i,false) := by
      simpa [gridOrientation] using congrFun ho i
    change p.1 i = q.1 i ∧ gridPick p (i,true) = gridPick q (i,true)
    omega
  exact Prod.ext (funext fun i => (hu i).1) (funext fun i => (hu i).2)

/-- Every pattern has at most one preimage per orientation vector. -/
theorem gridPatterns_count (hd : gridDisjoint N) (hx : ∀ x ∈ X, activeBox N x) :
    X.card * (∏ i, N i) ≤ (gridPatterns N X).card * 2^d := by
  let f := fun p : GridSource d => (gridPattern p,gridOrientation p)
  have hm : Set.MapsTo f ↑(correctionGrid N X)
      ↑(gridPatterns N X ×ˢ (univ : Finset (Fin d → Bool))) :=
    fun _ hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
  have hi : Set.InjOn f ↑(correctionGrid N X) := by
    intro p hp q hq he
    exact grid_recover hd hx hp hq (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hc := card_le_card_of_injOn f hm hi
  simpa only [correctionGrid_card,card_product,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] using hc

theorem gridPattern_balances {L : SplitRows k} {B : Finset ℕ}
    {N : Fin (k-1) → ℕ} {X : Finset (Fin (k-1) → ℤ)} {p : GridSource (k-1)}
    (hd : gridDisjoint N) (hx : ∀ x ∈ X, activeBox N x)
    (hr : ∀ x ∈ X, representsGrid L B x) (hp : p ∈ correctionGrid N X) :
    balances L B (gridPattern p) := by
  obtain ⟨U,hu,he⟩ := hr _ (mem_product.mp hp).1
  refine ⟨U,gridPick p,hu,gridPick_injective hd hx hp,rfl,?_⟩
  intro i
  have hs := (grid_bounds hx hp i).2.2.1
  rw [he i] at hs
  omega

/-- Before discarding vectors on the coordinate hyperplanes. -/
def boundedBox (N : Fin d → ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ i, -(N i : ℤ) ≤ x i ∧ x i ≤ N i

/-- A zero coordinate can be replaced by any digit in [0,Nᵢ).
Each resulting vector has all coordinates in the original box. -/
theorem grid_zero_count (hn : ∀ i, 0 < N i)
    (hx : ∀ x ∈ X, boundedBox N x) (i : Fin d) :
    (X.filter fun x => x i = 0).card * N i ≤ 3^d * (∏ j, N j) := by
  let Z := X.filter fun x => x i = 0
  let box := Fintype.piFinset (fun j => Icc (-(N j : ℤ)) (N j : ℤ))
  let f : (Fin d → ℤ) × ℕ → (Fin d → ℤ) :=
    fun p j => if j = i then (p.2 : ℤ) else p.1 j
  have hm : Set.MapsTo f ↑(Z ×ˢ range (N i)) ↑box := by
    intro p hp
    obtain ⟨hz,ha⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro j
    refine mem_Icc.mpr ?_
    by_cases hj : j = i
    · subst j
      have hb := mem_range.mp ha
      simp only [f,ite_true]
      omega
    simpa only [f,ite_eq_right hj] using hx _ (mem_filter.mp hz).1 j
  have hi : Set.InjOn f ↑(Z ×ˢ range (N i)) := by
    intro p hp q hq he
    have hp' := (mem_filter.mp (mem_product.mp hp).1).2
    have hq' := (mem_filter.mp (mem_product.mp hq).1).2
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · subst j
        exact hp'.trans hq'.symm
      simpa [f,hj] using congrFun he j
    · simpa [f] using congrFun he i
  have h := card_le_card_of_injOn f hm hi
  rw [card_product,card_range] at h
  refine h.trans ?_
  calc
    box.card ≤ ∏ j, (3 * N j) := by
      unfold box
      rw [Fintype.card_piFinset]
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro j _
      rw [Int.card_Icc]
      have hnj := hn j
      omega
    _ = _ := by simp [prod_mul_distrib]

/-- Count all coordinate hyperplanes by a union bound. -/
theorem grid_discard (hx : ∀ x ∈ X, boundedBox N x) :
    X.card ≤ (X.filter (activeBox N)).card + ∑ i, (X.filter fun x => x i = 0).card := by
  let Z := fun i => X.filter fun x => x i = 0
  have hs : X ⊆ X.filter (activeBox N) ∪ univ.biUnion Z := by
    intro x hx'
    by_cases he : ∀ i, x i ≠ 0
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx', fun i =>
        ⟨(hx x hx' i).1,(hx x hx' i).2,he i⟩⟩))
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hx',hi⟩⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

end Rigidity
