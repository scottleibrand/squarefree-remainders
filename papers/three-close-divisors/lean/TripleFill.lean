import TripleTransfer

/- An unordered set of cells may be reached by many histories.
Distribute one prime per occupied cell only after deduplicating it. -/
namespace TripleCount
open Finset Real
open scoped Classical
noncomputable section

abbrev Tiles := Finset ℕ
abbrev Draw (I : Tiles) := ∀ i ∈ I, ℕ
def picks (I : Tiles) (x : Draw I) := I.attach.image (fun i => x i.val i.property)
def fillings (P : ℕ → Tiles) (I : Tiles) := (I.pi (fun i => P i)).image (picks I)

variable {P : ℕ → Tiles} (dis : ∀ i j p, p ∈ P i → p ∈ P j → i = j)
include dis

lemma pick_unique {I J : Tiles} {x : Draw I} {y : Draw J}
    (hx : x ∈ I.pi P) (hy : y ∈ J.pi P) (eq : picks I x = picks J y) :
    ∀ i (hi : i ∈ I), ∃ hj : i ∈ J, x i hi = y i hj := by
  intro i hi
  have h : x i hi ∈ picks I x := mem_image.mpr ⟨⟨i,hi⟩, mem_attach _ _,rfl⟩
  rw [eq] at h
  obtain ⟨⟨j,hj⟩,_,e⟩ := mem_image.mp h
  change y j hj = x i hi at e
  have a := mem_pi.mp hy j hj
  rw [e] at a
  have ij := dis i j _ (mem_pi.mp hx i hi) a
  subst j
  exact ⟨hj,e.symm⟩

lemma filling_mass (I : Tiles) :
    ∑ S ∈ fillings P I, weight S = ∏ i ∈ I, ∑ p ∈ P i, (1:ℝ)/p := by
  have inj : Set.InjOn (picks I) ↑(I.pi P) := by
    intro x hx y hy e
    funext i hi
    exact (pick_unique dis hx hy e i hi).choose_spec
  rw [fillings,sum_image inj,prod_sum]
  refine sum_congr rfl ?_
  intro x hx
  have one : Set.InjOn (fun i : ↥I => x i.val i.property) ↑I.attach := by
    rintro ⟨i,hi⟩ _ ⟨j,hj⟩ _ e
    change x i hi = x j hj at e
    have a := mem_pi.mp hx i hi
    rw [e] at a
    exact Subtype.ext (dis i j _ a (mem_pi.mp hx j hj))
  rw [weight,picks,prod_image one]

theorem families (F : Finset Tiles) :
    ∑ S ∈ F.biUnion (fillings P), weight S =
      ∑ I ∈ F, ∏ i ∈ I, ∑ p ∈ P i, (1:ℝ)/p := by
  have sep : Set.PairwiseDisjoint (↑F) (fillings P) := by
    intro I _ J _ ne
    apply Finset.disjoint_left.mpr
    intro S hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,e⟩ := mem_image.mp ht
    apply ne
    exact Subset.antisymm (fun i hi => (pick_unique dis hx hy e.symm i hi).choose)
      (fun j hj => (pick_unique dis hy hx e j hj).choose)
  rw [sum_biUnion sep]
  exact sum_congr rfl fun i _ => filling_mass dis i

theorem countFillings {A : ℝ} (ha : 1 < A) {N : ℕ} (hn : 2 ≤ N)
    (big : 128*A ≤ log N) (F : Finset Tiles)
    (pr : ∀ i, ∀ p ∈ P i, Nat.Prime p)
    (ok : ∀ I ∈ F, ∀ S ∈ fillings P I,
      Free (log A) S (fun p => log p) ∧ ∑ p ∈ S, log p ≤ log N / 4) :
    (N:ℝ)/(4*log N) * (∑ I ∈ F, ∏ i ∈ I, ∑ p ∈ P i, (1:ℝ)/p)
      ≤ (exceptions A N).card := by
  rw [← families dis F]
  have data (S) (hs : S ∈ F.biUnion (fillings P)) :
      (∀ p ∈ S, Nat.Prime p) ∧ Free (log A) S (fun p => log p) ∧
      128 ≤ (N:ℝ)/↑(∏ p ∈ S, p : ℕ) ∧
      A*↑(∏ p ∈ S, p : ℕ)*log N ≤ (N:ℝ)/↑(∏ p ∈ S, p : ℕ)/4 := by
    obtain ⟨I,hi,h⟩ := mem_biUnion.mp hs
    have ps : ∀ p ∈ S, Nat.Prime p := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      intro p hp
      obtain ⟨⟨i,hii⟩,_,rfl⟩ := mem_image.mp hp
      exact pr i _ (mem_pi.mp hx i hii)
    obtain ⟨a,b⟩ := ok I hi S h
    exact ⟨ps,a,StefPrime.smallBase ha big (prod_pos fun p hp => (ps p hp).pos)
      ((StefCount.logProd S ps).le.trans b)⟩
  exact realize ha hn _ (fun S h => (data S h).1) (fun S h => (data S h).2.1)
    (fun S h => (data S h).2.2.1) (fun S h => (data S h).2.2.2)
end
end TripleCount
#print axioms TripleCount.countFillings
