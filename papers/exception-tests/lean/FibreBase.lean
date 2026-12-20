import PriceLeast

/-! Record small covers of all legal exponents in a fixed reduced class modulo 36. Each extra prime must take part. The local modulus already contains 9. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound Law.Far
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def permitted (s : Finset ℕ) := Envelope.Good s ∧ 3 ∉ s
def M (s : Finset ℕ) := 36*modulus s
def primes (T : ℕ) := (pool T).erase 3
def menu (T : ℕ) := (primes T).powerset.filter (fun s => P s < T)
def participates (L a p : ℕ) := ∃ j < L, Hit p a j
def useful (c L : ℕ) (s : Finset ℕ) (a : ℕ) :=
  a ≡ c [MOD 36] ∧ a.Coprime (M s) ∧ (∀ j < L, Blocks (insert 3 s) a j) ∧
    ∀ p ∈ s, participates L a p
def G (c L : ℕ) (s : Finset ℕ) := (range (M s)).filter (useful c L s)
def mass (c L T : ℕ) := ∑ s ∈ menu T, ((G c L s).card:ℝ)/M s
def holds (c L : ℕ) (s : Finset ℕ) (n : ℕ) := n%M s ∈ G c L s
def target (S : ℕ → Prop) (c n : ℕ) := S n ∧ n ≡ c [MOD 36] ∧ failure n

lemma pos (h : permitted s) : 0 < M s := Nat.mul_pos (by decide) (mod_pos h.1)
lemma mem (ht : s ∈ menu T) : permitted s ∧ s ⊆ primes T ∧ P s < T := by
  obtain ⟨sub,lo⟩ := mem_filter.mp ht
  have le := mem_powerset.mp sub
  exact ⟨⟨fun p hp => pool_good T p (mem_erase.mp (le hp)).2,fun h =>
    (mem_erase.mp (le h)).1 rfl⟩,le,lo⟩

lemma belongs (h : permitted s) (lo : P s < T) : s ∈ menu T := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,lo⟩
  intro p hp
  have le : p ≤ P s := Nat.le_of_dvd (prod_pos (fun q hq => (h.1 q hq).1.pos))
    (dvd_prod_of_mem (fun x => x) hp)
  exact mem_erase.mpr ⟨fun e => h.2 (e ▸ hp),mem_filter.mpr ⟨mem_range.mpr (by omega),h.1 p hp⟩⟩

lemma away (h : Allowed p) (ne : p ≠ 3) : Nat.Coprime 36 p := by
  have a := coprime_two h
  have b := (Nat.coprime_primes Nat.prime_three h.1).mpr (Ne.symm ne)
  exact (a.pow_left 2).mul_left (b.pow_left 2)

lemma relatively (h : permitted s) : Nat.Coprime 36 (modulus s) :=
  Nat.Coprime.prod_right fun p hp =>
    (away (h.1 p hp) (fun e => h.2 (e ▸ hp))).pow_right 2

lemma contains (hp : p ∈ insert 3 s) : p^2 ∣ M s := by
  rcases mem_insert.mp hp with rfl | h
  · exact dvd_mul_of_dvd_left (by decide : 3^2 ∣ 36) _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q^2) h) _

lemma applied (h : holds c L s n) : useful c L s n := by
  obtain ⟨_,hc,co,u,v⟩ := mem_filter.mp h
  have e : n ≡ n%M s [MOD M s] := Nat.ModEq.symm (Nat.mod_mod ..)
  refine ⟨(e.of_dvd (dvd_mul_right ..)).trans hc,unit_mod e co,?_,?_⟩
  · intro j hj
    obtain ⟨p,hp,hit⟩ := u j hj
    exact ⟨p,hp,Nat.ModEq.trans hit (e.symm.of_dvd (contains hp))⟩
  intro p hp
  obtain ⟨j,hj,hit⟩ := v p hp
  exact ⟨j,hj,Nat.ModEq.trans hit (e.symm.of_dvd (contains (mem_insert_of_mem hp)))⟩

theorem lose (hs : permitted s) (h : holds c L s n) (nx : n ≤ 2^L) :
    n ≡ c [MOD 36] ∧ failure n := by
  obtain ⟨u,co,v,_⟩ := applied h
  have odds := co.of_dvd_right (show 2 ∣ M s from dvd_mul_of_dvd_left (by decide : 2 ∣ 36) _)
  refine ⟨u,Nat.coprime_two_left.mp odds.symm,?_⟩
  intro e lt good
  obtain ⟨p,hp,hit⟩ := v e ((Nat.pow_lt_pow_iff_right
    (by decide : 1 < (2:ℕ))).mp (lt.trans_le nx))
  have pr : p.Prime := by
    rcases mem_insert.mp hp with rfl|g
    · exact Nat.prime_three
    exact (hs.1 p g).1
  exact Nat.squarefree_iff_prime_squarefree.mp good p pr
    (by rw [← pow_two];exact (Nat.modEq_iff_dvd' lt.le).mp hit)

end
end ShiftGap.Price.Fibre
