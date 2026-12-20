import EarlyUpper

/-! Fill the tests missed by an arbitrary finite pattern. Matching r new
primes with r tests gives r! distinct residue classes if all the new orders
are greater than the window length. The basic one-class bound needs no
condition on those orders. -/
namespace ShiftGap.Early
open Finset Real Filter Branch
open scoped Classical Topology
noncomputable section

variable {s t : Finset ℕ} {m L : ℕ}

def sample (L : ℕ) (s : Finset ℕ) := (Ioc 0 (D s)).filter (thru L s)
abbrev vacancies (L m : ℕ) (s : Finset ℕ) := Envelope.left s m L
abbrev Filling (L m : ℕ) (s t : Finset ℕ) := ↥t ≃ ↥(vacancies L m s)

lemma combine (hs : Envelope.Good s) (ht : Envelope.Good t) : Envelope.Good (s ∪ t) :=
  fun q hq => (mem_union.mp hq).elim (hs q) (ht q)

theorem realize (hs : Envelope.Good s) (ht : Envelope.Good t) (dis : Disjoint s t)
    (a : Filling L m s t) :
    ∃ n ∈ sample L (s ∪ t), ∀ q : ↥t, Hit q.1 n (1+(a q).1) := by
  let U := s ∪ t
  let value := fun q => if h : q ∈ t then 2^(1+(a ⟨q,h⟩).1) else m
  have ok : Envelope.Good U := combine hs ht
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset value (fun q => q^2)
    U (fun q hq => pow_ne_zero 2 (ok _ hq).1.ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (ok p hp).1 (ok q hq).1).mpr ne).pow 2 2)
  have cop : Nat.Coprime 2 (modulus U) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (ok q hq)).pow_right _)
  obtain ⟨c,hc,hb'⟩ := Nat.chineseRemainder cop 1 b
  let n := c % D U
  have eq : n ≡ c [MOD D U] := Nat.mod_modEq ..
  obtain ⟨two,all⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr eq
  have odd : Odd n := Nat.odd_iff.mpr (two.trans hc)
  have spec (q : ℕ) (hq : q ∈ U) : n ≡ value q [MOD q^2] :=
    ((all.trans hb').of_dvd (dvd_prod_of_mem (fun q => q^2) hq)).trans (hb q hq)
  have new (q : ↥t) : Hit q.1 n (1+(a q).1) := by
    have e := spec q.1 (mem_union.mpr (Or.inr q.2))
    rw [show value q.1 = 2^(1+(a q).1) from dite_eq_left q.2] at e
    exact e.symm
  have pos : 0 < n := by obtain ⟨i,h⟩ := odd;omega
  have mem : n ∈ Ioc 0 (D U) := mem_Ioc.mpr ⟨pos,(Nat.mod_lt _ (D_pos ok)).le⟩
  refine ⟨n,mem_filter.mpr ⟨mem,odd,?_⟩,new⟩
  intro i hi
  by_cases act : Blocks s m (1+i)
  · obtain ⟨q,hq,hit⟩ := act
    have mem : q ∈ U := mem_union.mpr (Or.inl hq)
    have e := spec q mem
    have out : q ∉ t := disjoint_left.mp dis hq
    rw [show value q = m from dite_eq_right out] at e
    exact ⟨q,mem,Nat.ModEq.trans hit e.symm⟩
  have miss : i ∈ vacancies L m s :=
    Envelope.left_mem.mpr ⟨hi,fun q hq hit => act ⟨q,hq,hit⟩⟩
  obtain ⟨q,eq⟩ := a.surjective ⟨i,miss⟩
  exact ⟨q.1,mem_union.mpr (.inr q.2),by simpa only [eq] using new q⟩

def bijection (eq : t.card = (vacancies L m s).card) : Filling L m s t :=
  Fintype.equivOfCardEq (by simpa using eq)

theorem at_least_one (hs : Envelope.Good s) (ht : Envelope.Good t) (dis : Disjoint s t)
    (eq : t.card = (vacancies L m s).card) : 1 ≤ (sample L (s ∪ t)).card := by
  obtain ⟨n,h,_⟩ := realize hs ht dis (bijection eq)
  exact card_pos.mpr ⟨n,h⟩

theorem factorial (hs : Envelope.Good s) (ht : Envelope.Good t) (dis : Disjoint s t)
    (eq : t.card = (vacancies L m s).card) (long : ∀ q ∈ t, L < period q) :
    t.card.factorial ≤ (sample L (s ∪ t)).card := by
  let b := bijection eq
  have choices (perm : Equiv.Perm ↥t) :
      ∃ n : ↥(sample L (s ∪ t)), ∀ q : ↥t, Hit q.1 n.val (1+(b (perm q)).val) := by
    obtain ⟨n,mem,h⟩ := realize hs ht dis (perm.trans b)
    exact ⟨⟨n,mem⟩,h⟩
  choose f hf using choices
  have inj : Function.Injective f := by
    intro perm σ equal
    apply Equiv.ext
    intro q
    have h := hf perm q
    rw [equal] at h
    have e := (ShiftGap.periodic (ht q.1 q.2)).mp (Nat.ModEq.trans h (Nat.ModEq.symm (hf σ q)))
    have up (j : ↥t) : 1+(b j).val < period q.val := by
      have a := (Envelope.left_mem.mp (b j).property).1
      have c := long q.1 q.2
      omega
    apply b.injective
    exact Subtype.ext (Nat.add_left_cancel (e.eq_of_lt_of_lt (up _) (up _)))
  simpa only [Fintype.card_perm,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end
end ShiftGap.Early
