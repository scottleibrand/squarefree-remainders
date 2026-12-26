import PairTranslateSlice

/-! The low range only needs an injection. Two distinct roots with a
common multiplier would add to a nonzero multiple of the modulus. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}
open Filter Real
variable {β : ℝ}

lemma no_collision {x y : ℕ} (pr : v.Prime) (big : 2 < v)
    (xp : x.Prime) (vx : v < x) (xy : x < y) (small : y+x < v^2)
    (e : (y:ZMod (v^2))^2=x^2) : False := by
  have nx := (xp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pr.pos vx)).symm
  have aux (n : ℕ) (pos : 0 < n) (lt : n < v^2) (z : (n:ZMod (v^2)) = 0) : False :=
    (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff n _).mp z)
  have eq : ((y-x:ℕ):ZMod (v^2)) * ((y+x:ℕ):ZMod (v^2)) = 0 := by
    rw [Nat.cast_sub xy.le, Nat.cast_add, mul_comm, ← sq_sub_sq, e, sub_self]
  have uni (n : ℕ) (nd : ¬ v ∣ n) : IsUnit (n:ZMod (v^2)) :=
    (ZMod.isUnit_iff_coprime n _).mpr ((pr.coprime_iff_not_dvd.mpr nd).symm.pow_right _)
  by_cases d : v ∣ y+x
  · have nd : ¬ v ∣ y-x := by
      intro h
      have dd : v ∣ 2*x := by
        rw [show 2*x = y+x-(y-x) by omega]
        exact Nat.dvd_sub d h
      exact (pr.dvd_mul.mp dd).elim (Nat.not_dvd_of_pos_of_lt (by decide) big)
        (pr.coprime_iff_not_dvd.mp nx)
    exact aux _ (by omega : 0 < y+x) small ((uni _ nd).mul_left_cancel (eq.trans (mul_zero _).symm))
  exact aux (y-x) (by omega) (by omega) ((uni _ d).mul_right_cancel (eq.trans (zero_mul _).symm))

lemma low_count (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2)
    (big : 2 ≤ V) (short : 4*U < V^2) : S.card ≤ V*(X/U^2) := by
  rw [split_slices valid]
  calc
    _ ≤ ∑ _ ∈ primes V, X/U^2 := by
      refine sum_le_sum ?_
      intro v m
      obtain ⟨⟨low,_⟩,pr⟩ := PairLifts.prime_mem.mp m
      have spec (x) (h : x ∈ slice S v) : PairBox.valid X U V t x v :=
        valid (x,v) (in_slice.mp h)
      have choose (x) : ∃ h : ℕ, x ∈ slice S v →
          h ∈ Icc 1 (X/U^2) ∧ (h:ZMod (v^2))*x^2=(t:ZMod (v^2)) := by
        by_cases b : x ∈ slice S v
        · obtain ⟨h,a⟩ := multiplier (spec x b)
          exact ⟨h,fun _ => a⟩
        exact ⟨0,fun s => (b s).elim⟩
      choose h job using choose
      have nc (x) (a : x ∈ slice S v) (y) (b : y ∈ slice S v) (lt : x < y) (e : h x = h y) : False := by
        have hx := (job x a).2
        have hy := (job y b).2
        rw [← e] at hy
        have u := unit_t pr (spec x a).2.2.2.2.2.2.2.2.1
        rw [← hx] at u
        obtain ⟨xp,_,vx,_,hi,_⟩ := spec x a
        have hy' := (spec y b).2.2.2.2.1
        exact no_collision pr (by omega) xp vx lt
          (lt_of_le_of_lt (by omega : y+x ≤ 4*U) (short.trans_le (Nat.pow_le_pow_left low.le _)))
          ((isUnit_of_mul_isUnit_left u).mul_left_cancel (hy.trans hx.symm))
      calc
        _ ≤ (Icc 1 (X/U^2)).card := by
          apply card_le_card_of_injOn h (fun x a => (job x a).1)
          intro x a y b e
          rcases lt_trichotomy x y with l|l|l
          · exact (nc x a y b l e).elim
          · exact l
          exact (nc y b x a l e.symm).elim
        _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (PairLifts.prime_size V)

#print axioms low_count
end
end PairEnergy
