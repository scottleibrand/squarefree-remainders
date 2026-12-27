import GapOrbit

/-! A row can serve several wheel positions, but only one class modulo the
gcd of its period and the wheel size. Assign nonnegative integer prices. -/
namespace FuturePair.GapDebit
open Finset ShiftGap Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {M L p n : ℕ} {s W : Finset ℕ}

theorem rowPrice (mp : 0 < M) (m : M ∣ L) (hp : Allowed p)
    (full : period p ∣ L) (w : ℕ → ℕ) (a : ℕ) (hit : Hit p n a) :
    (∑ x ∈ range L with Hit p n (1+x), w ((1+x)%M)) ≤
      L / Nat.lcm M (period p) *
        ∑ i ∈ range M with i ≡ a [MOD M.gcd (period p)], w i := by
  let f x := (1+x)%M
  let A := (range L).filter fun x => Hit p n (1+x)
  let B := (range M).filter fun i => i ≡ a [MOD M.gcd (period p)]
  have md (x) : f x ≡ 1+x [MOD M] := by simp [Nat.ModEq,f]
  have inc : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),
      ((md x).of_dvd (Nat.gcd_dvd_left ..)).trans
        (((periodic hp).mp (Nat.ModEq.trans hx' hit.symm)).of_dvd (Nat.gcd_dvd_right ..))⟩
  change (∑ x ∈ A, w (f x)) ≤ _ * ∑ i ∈ B, w i
  rw [← sum_fiberwise_of_maps_to inc, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let T := A.filter fun x => f x = i
  have size : T.card ≤ L / Nat.lcm M (period p) := by
    refine ProjectedRows.commonCount _ (Nat.lcm_dvd m full)
      (fun x hx => mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1)
      ?_ (Nat.lcm_pos mp (finOrder hp).orderOf_pos)
    intro x hx y hy le
    obtain ⟨xx,xi⟩ := mem_filter.mp hx
    obtain ⟨yy,yi⟩ := mem_filter.mp hy
    have same := md x
    rw [xi,← yi] at same
    exact Nat.lcm_dvd ((Nat.modEq_iff_dvd' le).mp
      (Nat.ModEq.add_left_cancel' 1 (same.symm.trans (md y))))
      ((Nat.modEq_iff_dvd' le).mp (Nat.ModEq.add_left_cancel' 1
        ((periodic hp).mp (Nat.ModEq.trans (mem_filter.mp xx).2
          (Nat.ModEq.symm (mem_filter.mp yy).2)))))
  calc
    _ = ∑ _x ∈ T, w i := sum_congr rfl fun _ hx => congrArg w (mem_filter.mp hx).2
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ size

/-- Pay for each surviving position from a hit or from the remaining gaps. -/
theorem priceBudget (w : ℕ → ℕ) (n L : ℕ) (c : ℕ → ℕ)
    (price : ∀ p ∈ s \ W, (∑ x ∈ range L with Hit p n (1+x), w x) ≤ c p) :
    (∑ x ∈ left W n L, w x) ≤ (∑ x ∈ left s n L, w x) + ∑ p ∈ s \ W, c p := by
  let f (p x : ℕ) := if Hit p n (1+x) then w x else 0
  have pay : (∑ x ∈ range L, ∑ p ∈ s \ W, f p x) ≤ ∑ p ∈ s \ W, c p := by
    rw [sum_comm]
    exact sum_le_sum fun p hp => (sum_filter (fun x => Hit p n (1+x)) w).symm.le.trans
      (price p hp)
  refine le_trans ?_ (Nat.add_le_add_left pay _)
  have rep (v) : left v n L = (range L).filter (fun x => ∀ p ∈ v, ¬ Hit p n (1+x)) := by
    ext; rw [left_mem,mem_filter,mem_range]
  rw [rep,rep]
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  split
  next yes =>
    split
    · exact Nat.le_add_right ..
    next no =>
      push Not at no
      obtain ⟨p,hp,h⟩ := no
      have mem : p ∈ s \ W := mem_sdiff.mpr ⟨hp,fun e => yes p e h⟩
      have b := single_le_sum (f := fun q => f q x) (fun q _ => Nat.zero_le _) mem
      rw [zero_add]; simpa only [f, ite_eq_left h] using b
  · exact Nat.zero_le _

#print axioms rowPrice
#print axioms priceBudget
end
end FuturePair.GapDebit
