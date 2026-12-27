import GapPrices
import Mathlib.Combinatorics.Hall.Finite

/-! A local strict Hall inequality for minimal covers, with one token
per nonzero displacement at each selected prime coordinate. -/
namespace FuturePair.CoordinateHall
open Finset ShiftGap Strip Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- If a nonempty set has too few neighbours, some nonempty subset
can absorb all its neighbours, using each element at most once. -/
theorem reverseMatch {α : Type} (N : α → Finset ℕ) (S : Finset α)
    (pos : S.Nonempty) (small : (S.biUnion N).card ≤ S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ f : ↥(T.biUnion N) → α,
      Function.Injective f ∧ ∀ p, f p ∈ T ∧ p.val ∈ N (f p) := by
  let bad := S.powerset.filter fun t => t.Nonempty ∧ (t.biUnion N).card ≤ t.card
  obtain ⟨T,ht,least⟩ := exists_min_image bad card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pos,small⟩⟩
  obtain ⟨ts,hn,weak⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  let A (p : ↥(T.biUnion N)) := T.filter fun x => p.val ∈ N x
  refine ⟨T,sub,hn,?_⟩
  have hall : ∀ U : Finset ↥(T.biUnion N), U.card ≤ (U.biUnion A).card := by
    intro U
    by_contra! lt
    let V := U.biUnion A
    let B := U.image Subtype.val
    have size : B.card = U.card := card_image_of_injective _ Subtype.val_injective
    have bs : B ⊆ T.biUnion N := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      exact x.property
    have vs : V ⊆ T := by
      intro x hx
      obtain ⟨p,_,h⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp h).1
    have vn : V.Nonempty := by
      obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt)
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp p.property
      exact ⟨x,mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,h⟩⟩⟩
    have rem : (T \ V).biUnion N ⊆ T.biUnion N \ B := by
      intro p hp
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp hp
      obtain ⟨yes,no⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,yes,h⟩,?_⟩
      intro hit
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
      exact no (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨yes,h⟩⟩)
    have l := card_le_card rem
    have b := card_sdiff_add_card_eq_card bs
    have v := card_sdiff_add_card_eq_card vs
    change V.card < U.card at lt
    exact (not_lt.mpr (least (T \ V) (mem_filter.mpr ⟨mem_powerset.mpr
      ((sdiff_subset).trans sub),card_pos.mp (by omega),by omega⟩)))
      (card_lt_card (sdiff_ssubset vs vn))
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f,hf,fun p => mem_filter.mp (h p)⟩

abbrev Slot := Σ _ : ℕ, ℕ
def tickets (Q : Finset ℕ) : Finset Slot := Q.sigma fun q => range (q-1)

variable {s Q : Finset ℕ} {n : ℕ}

theorem strict (hs : Good s) (hc : minimal s n) (pos : Q.Nonempty)
    (pr : ∀ q ∈ Q, q.Prime) (used : ∀ q ∈ Q, (active s q).Nonempty) :
    (∑ q ∈ Q, (q-1)) < (Q.biUnion (active s)).card := by
  by_contra! small
  let N (x : Slot) := active s x.1
  obtain ⟨q,hq⟩ := pos
  have one : (tickets Q).Nonempty := ⟨⟨q,0⟩,mem_sigma.mpr
    ⟨hq,mem_range.mpr (by change 0 < q-1; have := (pr q hq).two_le; omega)⟩⟩
  have inc : (tickets Q).biUnion N ⊆ Q.biUnion (active s) := by
    intro p hp
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨x.1,(mem_sigma.mp hx).1,h⟩
  have bad : ((tickets Q).biUnion N).card ≤ (tickets Q).card := by
    rw [tickets,card_sigma]
    simp only [card_range]
    exact (card_le_card inc).trans small
  obtain ⟨T,sub,⟨t,ht⟩,f,inj,fit⟩ := reverseMatch N _ one bad
  let U := T.biUnion N
  let R := s \ U
  let P := T.image Sigma.fst
  have prime (i) (hi : i ∈ P) : i.Prime := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact pr _ (mem_sigma.mp (sub hx)).1
  have cp (i) (hi : i ∈ P) : i.Coprime (cycle R) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨yes,no⟩ := mem_sdiff.mp hp
    exact (pr _ (mem_sigma.mp (sub hx)).1).coprime_iff_not_dvd.mpr fun dv =>
      no (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨yes,dv⟩⟩)
  have proper : R ⊂ s := by
    obtain ⟨p,hp⟩ := used _ (mem_sigma.mp (sub ht)).1
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (mem_filter.mp hp).1)).2
      (mem_biUnion.mpr ⟨t,ht,hp⟩)⟩
  apply hc.2 R proper
  intro e
  have free (i) (hi : i ∈ P) : ∃ j : ℕ, ∀ p : ↥U, (f p).1 = i → ∀ k, k ≡ j [MOD i] →
      ¬ Hit p.val n (e+k*cycle R) := by
    by_contra! full
    choose a ha v hv hit using full
    have pair (j : ℕ) : i ∣ period (a j).val := by
      rw [← ha j]
      exact (mem_filter.mp (fit (a j)).2).2
    have toRange (j) (_ : j ∈ range i) : (f (a j)).2 ∈ range (i-1) := by
      have z := (mem_sigma.mp (sub (fit (a j)).1)).2
      rwa [ha j] at z
    have distinct : Set.InjOn (fun j => (f (a j)).2) (range i) := by
      intro j hj k hk eq
      have same : a j = a k := inj (Sigma.ext ((ha j).trans (ha k).symm) (heq_of_eq eq))
      have h := hit k
      rw [← same] at h
      have mem := (mem_filter.mp (fit (a j)).2).1
      exact ((hv j).symm.trans ((Strip.unique (hs _ mem) (pair j) (cp i hi) (hit j) h).trans (hv k))).eq_of_lt_of_lt
        (mem_range.mp hj) (mem_range.mp hk)
    have le := card_le_card_of_injOn _ toRange distinct
    rw [card_range,card_range] at le
    have := (prime i hi).pos
    omega
  choose! a ha using free
  obtain ⟨j,hj⟩ := Nat.chineseRemainderOfFinset a id P (fun i hi => (prime i hi).ne_zero)
    (fun i hi k hk ne => (Nat.coprime_primes (prime i hi) (prime k hk)).mpr ne)
  obtain ⟨p,hp,h⟩ := hc.1 (e+j*cycle R)
  by_cases hu : p ∈ U
  · let u : ↥U := ⟨p,hu⟩
    let i := (f u).1
    have hi : i ∈ P := mem_image_of_mem _ (fit u).1
    -- The row need not repeat modulo i. Avoid its entire displacement class.
    exact (ha i hi u rfl j (hj i hi) h).elim
  · have mem : p ∈ R := mem_sdiff.mpr ⟨hp,hu⟩
    exact ⟨p,mem,move (hs p hp) (dvd_prod_of_mem period mem) h⟩

/-- Every used prime at least B charges its own layer or a higher one.
At most one ordinary supplier per used prime in the tail. -/
theorem tail (hs : Good s) (hc : minimal s n) (B : ℕ) (pos : Q.Nonempty)
    (spec : ∀ q, q ∈ Q ↔ q.Prime ∧ B ≤ q ∧ (active s q).Nonempty) :
    1 + (∑ q ∈ Q, (q-2)) ≤ ((special s).filter fun p => B ≤ peak p).card := by
  have pr : ∀ q ∈ Q, Nat.Prime q := fun q h => ((spec q).mp h).1
  have z := strict hs hc pos pr (fun q h => ((spec q).mp h).2.2)
  have sub : Q.biUnion (active s) ⊆ Q ∪ ((special s).filter fun p => B ≤ peak p) := by
    intro p hp
    obtain ⟨q,hq,mem⟩ := mem_biUnion.mp hp
    obtain ⟨m,d⟩ := mem_filter.mp mem
    have high := ((spec q).mp hq).2.1.trans (peak_ge (hs p m) (pr _ hq) d)
    by_cases w : Orders.W p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,w⟩,high⟩)
    rw [peak_ordinary (hs p m) w] at high
    exact mem_union_left _ ((spec p).mpr ⟨(hs p m).1,high,p,
      mem_filter.mpr ⟨m,by have v := (peak_spec (hs p m)).2; rwa [peak_ordinary (hs p m) w] at v⟩⟩)
  have l := z.trans_le ((card_le_card sub).trans (card_union_le ..))
  have e : (∑ q ∈ Q, (q-1)) = (∑ q ∈ Q, (q-2)) + Q.card := by
    calc
      _ = ∑ q ∈ Q, ((q-2)+1) := sum_congr rfl fun q h => by
        have := (pr q h).two_le
        omega
      _ = _ := by simp [sum_add_distrib]
  omega

#print axioms reverseMatch
#print axioms strict
#print axioms tail
end
end FuturePair.CoordinateHall
