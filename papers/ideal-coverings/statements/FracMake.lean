import FracIndex

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
variable {S : Finset ℕ} {I : ℕ → Ideal R}

def support (I : Ideal R) := (factors I).toFinset

omit [Infinite R] in
lemma rebuild {A : Ideal R} (hn : A ≠ 0) (F : Finset (Ideal R)) (sub : support A ⊆ F) :
    A = ∏ P ∈ F, P ^ (factors A).count P := by
  refine Eq.trans ?_ (prod_subset sub fun P _ hp => ?_)
  · unfold support
    symm
    exact (Finset.prod_multiset_map_count (factors A) id).symm.trans
      (by rw [Multiset.map_id];exact associated_iff_eq.mp (factors_prod hn))
  have h : P ∉ factors A := fun g => hp (Multiset.mem_toFinset.mpr g)
  rw [Multiset.count_eq_zero.mpr h,pow_zero]

def Chart.exactSupport (T : Chart S I) := ∀ i ∈ S,
  ((range T.m).filter fun p => T.d i p ≠ 0).image T.P = support (I i)

theorem make (big : ∀ i ∈ S, 2 ≤ absNorm (I i)) : ∃ T : Chart S I, T.exactSupport := by
  let H := S.biUnion fun i => support (I i)
  obtain ⟨m,P,inj,eq,sort⟩ := enumerate H absNorm
  let d (i p : ℕ) := if p < m then (factors (I i)).count (P p) else 0
  have sub (i : ℕ) (hi : i ∈ S) : support (I i) ⊆ (range m).image P := by
    erw [eq]
    exact fun _ hg => mem_biUnion.mpr ⟨i,hi,hg⟩
  have good (p : ℕ) (hp : p < m) : Prime (P p) := by
    have u : P p ∈ H := eq ▸ mem_image_of_mem P (mem_range.mpr hp)
    obtain ⟨i,_,g⟩ := mem_biUnion.mp u
    exact prime_of_factor _ (Multiset.mem_toFinset.mp g)
  have fac (i : ℕ) (hi : i ∈ S) : I i = ∏ p ∈ range m, P p ^ d i p := by
    have hn : I i ≠ 0 := fun h => by simpa [h] using big i hi
    refine (rebuild hn _ (sub i hi)).trans ?_
    rw [prod_image inj]
    exact prod_congr rfl fun p hp => by simp [d,mem_range.mp hp]
  have nz (i : ℕ) (hi : i ∈ S) : ∃ p ∈ range m, d i p ≠ 0 := by
    by_contra! all
    have unit : I i = 1 := (fac i hi).trans (prod_eq_one fun p hp => by rw [all p hp,pow_zero])
    simpa [unit] using big i hi
  obtain ⟨last,ok,rest⟩ := locate d nz fun _ p hp => ite_eq_right (not_lt.mpr hp)
  let n := (S.sup fun i => (range m).sup (d i))+1
  have depth (i : ℕ) (hi : i ∈ S) (p : ℕ) (hp : p < m) : d i p < n :=
    Nat.lt_succ_of_le ((le_sup (f := d i) (mem_range.mpr hp)).trans (le_sup (f := fun i => (range m).sup (d i)) hi))
  refine ⟨⟨m,n,P,d,last,good,inj,sort,fac,depth,ok,rest⟩,?_⟩
  intro i hi
  change ((range m).filter fun p => d i p ≠ 0).image P = _
  ext Q
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h,g⟩ := mem_filter.mp hp
    simp only [d,ite_eq_left (mem_range.mp h)] at g
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero g))
  intro h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (sub i hi h)
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by
    rw [show d i p = _ from ite_eq_left (mem_range.mp hp)]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)).ne'⟩,rfl⟩

#print axioms make
end
end Protected.IdealBound
