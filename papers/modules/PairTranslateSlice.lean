import PairEnergyConclusion
import PairBoxStatement
import PairLiftsBad

/-! Apply the fourth moment to the actual larger primes in the
slice at each smaller prime. No assumption on the fibres of h. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}

def slice (S : Finset (ℕ × ℕ)) (v : ℕ) := (S.filter fun p => p.2 = v).image Prod.fst

lemma in_slice {u : ℕ} : u ∈ slice S v ↔ (u,v) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨u',v'⟩,m,e⟩ := mem_image.mp h
    obtain ⟨m,hv⟩ := mem_filter.mp m
    dsimp only at e hv
    rwa [← e,← hv]
  exact fun m => mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨m,rfl⟩,rfl⟩

lemma split_slices (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2) :
    S.card = ∑ v ∈ primes V, (slice S v).card := by
  have sub : Set.MapsTo (fun z : ℕ × ℕ => z.2) (↑S : Set (ℕ×ℕ)) (↑(primes V) : Set ℕ) := by
    intro p m
    obtain ⟨_,pr,_,_,_,lo,hi,_⟩ := valid p m
    exact PairLifts.prime_mem.mpr ⟨⟨lo,hi⟩,pr⟩
  rw [card_eq_sum_card_fiberwise sub]
  apply sum_congr rfl
  intro v _
  exact (card_image_of_injOn fun _ a _ b e => Prod.ext e
    ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)).symm

lemma unit_t (pr : v.Prime) (nd : ¬ v ∣ t.natAbs) : IsUnit (t : ZMod (v^2)) := by
  have h := (ZMod.isUnit_iff_coprime _ (v^2)).mpr ((pr.coprime_iff_not_dvd.mpr nd).symm.pow_right 2)
  have e : (t.natAbs : ZMod (v^2)) = (|t| : ℤ) := by rw [← Int.natCast_natAbs,Int.cast_natCast]
  rw [e] at h
  rcases le_total 0 t with l|l
  · rwa [abs_of_nonneg l] at h
  rw [abs_of_nonpos l,Int.cast_neg] at h
  simpa using h.neg

lemma multiplier {u : ℕ} (ok : PairBox.valid X U V t u v) :
    ∃ h : ℕ, h ∈ Icc 1 (X/U^2) ∧ (h:ZMod (v^2))*u^2=(t:ZMod (v^2)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,j,hm,_,e⟩ := ok
  refine ⟨h,hm,?_⟩
  have z : (v:ZMod (v^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [← e,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,z,zero_mul,sub_zero,mul_comm]

lemma slice_bound (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2)
    (gap : 8*Q^2*Z < V^2) (tiny : 2*Q ≤ V) (fits : 2*U ≤ Q*Z)
    (aux : ∀ l ∈ L, 1 < l ∧ Q < l ∧ l ≤ 2*Q)
    (m : v ∈ primes V) :
    L.card*Z*(slice S v).card^4 ≤ 16384*L.card*Z*(X/U^2)^2*Q^4 +
        32*(X/U^2)*Q^3*translations (v^2) Z := by
  obtain ⟨⟨low,_⟩,pr⟩ := PairLifts.prime_mem.mp m
  rcases (slice S v).eq_empty_or_nonempty with empty|non
  · simp [empty]
  have spec (x) (h : x ∈ slice S v) := valid (x,v) (in_slice.mp h)
  have choose (x) : ∃ h : ℕ, x ∈ slice S v →
      h ∈ Icc 1 (X/U^2) ∧ (h:ZMod (v^2))*x^2=(t:ZMod (v^2)) := by
    by_cases b : x ∈ slice S v
    · obtain ⟨h,a⟩ := multiplier (spec x b)
      exact ⟨h,fun _ => a⟩
    exact ⟨0,fun s => (b s).elim⟩
  choose h job using choose
  apply result (q:=v^2) (h:=h) (t:=(t:ZMod (v^2)))
    (gap.trans_le (Nat.pow_le_pow_left low.le 2)) _ _ _ _ job
  · intro l a
    obtain ⟨p,lo,hi⟩ := aux l a
    exact ⟨p,lo,hi,(pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_left _⟩
  · intro x a
    obtain ⟨p,_,_,_,hi,_⟩ := spec x a
    exact mem_Icc.mpr ⟨p.pos,hi.trans fits⟩
  · intro l a x b
    have h : PairBox.valid X U V t x v := spec x b
    obtain ⟨p,_,lt,_⟩ := h
    obtain ⟨pl,_,hi⟩ := aux l a
    exact (p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  obtain ⟨x,mx⟩ := non
  exact unit_t pr (spec x mx).2.2.2.2.2.2.2.2.1

#print axioms slice_bound
end
end PairEnergy
