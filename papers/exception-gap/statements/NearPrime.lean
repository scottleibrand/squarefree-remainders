import NearOrders

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {p d z n : ℕ}

/-- Omit primes that never hit. A single phase per remaining prime
simultaneously describes every sublist. -/
lemma phases (hs : Good s) (n : ℕ) :
    ∃ (t : Finset ℕ) (a : ℕ → ℕ), t ⊆ s ∧ fraction t n = fraction s n ∧
      ∀ v ⊆ t, (missing period a v (cycle t):ℝ) = (cycle t:ℝ)*fraction v n := by
  let t := s.filter fun p => ∃ i, Hit p n (1+i)
  have sub : t ⊆ s := filter_subset ..
  have ht : Good t := fun p h => hs p (sub h)
  have eq (L : ℕ) : count t n L = count s n L := by
    rw [count,count]
    congr 1
    ext i
    rw [left_mem,left_mem]
    exact and_congr_right fun _ => ⟨fun h p hp z => h p (mem_filter.mpr ⟨hp,i,z⟩) z,
      fun h p hp => h p (sub hp)⟩
  have wit : ∀ p ∈ t, ∃ i, Hit p n (1+i) := fun p hp => (mem_filter.mp hp).2
  choose! a ha using wit
  have link (p) (hp : p ∈ t) (i) : Hit p n (1+i) ↔ i ≡ a p [MOD period p] := by
    have hit := ha p hp
    exact ⟨fun h => Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
      ((periodic (ht _ hp)).mp (Nat.ModEq.trans h (Nat.ModEq.symm hit))),
      fun u => Nat.ModEq.trans ((periodic (ht _ hp)).mpr (u.add_left 1)) hit⟩
  have extend {u v} (l : v ⊆ u) (g : Good u) :
      (count v n (cycle u):ℝ) = (cycle u:ℝ)*fraction v n := by
    have dv : cycle v ∣ cycle u := prod_dvd_prod_of_subset _ _ _ l
    obtain ⟨k,hk⟩ := dv
    rw [hk,mul_comm]
    exact whole (fun p hp => g p (l hp)) n k
  refine ⟨t,a,sub,?_,?_⟩
  · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (cycle_pos hs).ne' : (cycle s:ℝ) ≠ 0)
    rw [←extend sub hs,eq,←extend (Subset.refl s) hs]
  intro v hv
  rw [←extend hv ht]
  congr 1
  rw [missing,count]
  congr 1
  ext i
  rw [mem_filter,mem_range,left_mem]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
    not_congr (link p (hv hp) i).symm

lemma priced_pattern (zero : θ = 0) {z : ℕ} {η w : ℝ} (ep : 0 < η)
    (cost : ∀ (d a : ℕ → ℕ) (F : Finset ℕ) (H : ℕ), Legal copiesAt d F H →
      (missing d a F H:ℝ) ≤ H*η →
      (missing d a (short d F z) H:ℝ) ≤ (H:ℝ)*w) :
    ∃ (s : Finset ℕ) (n : ℕ), Good s ∧ bill s ≤ (z:ℝ)^2 ∧ fraction s n ≤ w := by
  obtain ⟨s,n,hs,u⟩ := Envelope.choose (zero.trans_lt ep)
  obtain ⟨t,a,sub,eq,all⟩ := phases hs n
  have ht : Good t := fun p hp => hs p (sub hp)
  have ct := cycle_pos ht
  have leg : Legal copiesAt period t (cycle t) := ⟨ct,fun _ hp => order_two (ht _ hp),
    fun _ hp => dvd_prod_of_mem _ hp,order_supply ht⟩
  have low := (all t (Subset.refl t)).trans_le
    (mul_le_mul_of_nonneg_left (eq.trans_le u.le) (by positivity))
  have out := cost period a t _ leg low
  have sub' : short period t z ⊆ t := filter_subset ..
  rw [all _ sub'] at out
  have g : Good (short period t z) := fun p hp => ht p (sub' hp)
  exact ⟨_,n,g,many_bill g (fun _ hp => (mem_filter.mp hp).2),
    le_of_mul_le_mul_left out (by positivity)⟩

/-- The supply hypothesis only involves the actual multiplicities.
The infimum θ may be zero without a single finite list attaining it. -/
theorem fast_patterns (h : Adequate copiesAt) (zero : θ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop, ∃ (s : Finset ℕ) (n : ℕ),
      Good s ∧ bill s ≤ (z:ℝ)^2 ∧ fraction s n ≤ exp (-c * scaleLen z) := by
  obtain ⟨c,cp,cut⟩ := affordable h
  refine ⟨c,cp,?_⟩
  filter_upwards [cut] with z hz
  obtain ⟨η,ep,cost⟩ := hz
  exact priced_pattern zero ep cost

#print axioms phases
#print axioms fast_patterns
end
end ShiftGap.Price.Shortlist
