import FibreTurn

/-! Drop the primes inactive in the shortened window. This makes every resulting progression reduced and controls later overlaps. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound Law.Far
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def low (L T : ℕ) (Q : Finset ℕ) (n : ℕ) :=
  ∃ u ⊆ Q, P u < T ∧ ∀ j < L, Blocks u n (1+j)

lemma trim (hc : c.Coprime 36) (hq : Envelope.Good Q)
    (lo : low (L+6) T Q n) :
    ∃ s ∈ menu T, s ⊆ Q ∧ ∃ i < 6, ∃ a ∈ G c L s, 2^(1+i)*a ≡ n [MOD modulus s] := by
  obtain ⟨u,sub,lim,v⟩ := lo
  obtain ⟨i,hi,at9⟩ := turn hc n
  let s := (u.erase 3).filter fun p => ∃ j < L, Hit p n (1+i+j)
  have su : s ⊆ u := fun _ h => (mem_erase.mp (mem_filter.mp h).1).2
  have sq := su.trans sub
  have ps : permitted s := ⟨fun p hp => hq p (sq hp),
    fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl⟩
  have bnd : P s < T := lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le su
    (fun p hp _ => (hq p (sub hp)).1.pos)) lim
  obtain ⟨a,ha,ac,eq⟩ := align ps (1+i) n c
  have act (p) (hp : p ∈ s) : participates L a p := by
    obtain ⟨j,hj,hit⟩ := (mem_filter.mp hp).2
    exact ⟨j,hj,pull ps ac at9 eq (mem_insert_of_mem hp) hit⟩
  have unit : a.Coprime (modulus s) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨j,_,h⟩ := act p hp
    exact unit_mod (Nat.ModEq.symm h) ((coprime_two (ps.1 p hp)).pow j 2)
  refine ⟨s,belongs ps bnd,sq,i,hi,a,mem_filter.mpr ⟨mem_range.mpr ha,ac,
    (unit_mod ac hc).mul_right unit,?_,act⟩,eq⟩
  intro j hj
  obtain ⟨p,hp,hit⟩ := v (i+j) (by omega)
  rw [← add_assoc] at hit
  have h : p ∈ insert 3 s := by
    by_cases e : p=3
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hp⟩,j,hj,hit⟩)
  exact ⟨p,h,pull ps ac at9 eq h hit⟩

end
end ShiftGap.Price.Fibre
