import ReverseSchedule
import LayerSurvival

/-! Arithmetic for a whole order, and the loss charged to a group
    with a fee for exceeding k rows. -/
namespace FuturePair.OrderGroups
open ShiftGap Finset

theorem quotient {s : Finset ℕ} {d b t z : ℕ}
    (good : ∀ p ∈ s, Allowed p ∧ Orders.W p)
    (same : ∀ p ∈ s, period p = d) (big : ∀ p ∈ s, 2^b ≤ p)
    (pos : 0 < t) (lt : t < d) (eq : 2^d-1 = (2^t-1)*z) :
    2*b*s.card ≤ d-t := by
  have hd : 0 < d := by omega
  have e : 2^d-1 = (∏ j ∈ ({t} : Finset ℕ), (2^j-1))*z := by simpa using eq
  have cap := (CycleBudget.primitive (J:={t}) (f:=fun j => 2^j-1)
    good same big hd e (by simp [pos,lt])).2
  have low : 2^(t-1) ≤ (2:ℕ)^t-1 := by
    have ht := Nat.sub_add_cancel pos
    have h : 2^t = 2^(t-1)*2 := by rw [← pow_succ, ht]
    have hh : 0 < (2:ℕ)^(t-1) := by positivity
    omega
  have hz : z < 2^(d-t+1) := by
    by_contra! h
    have a := Nat.mul_le_mul low h
    rw [← pow_add, show t-1+(d-t+1)=d by omega, ← eq] at a
    have h2 : 0 < (2:ℕ)^d := by positivity
    omega
  have nz : z ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    have g : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
    omega
  have x := Nat.log_lt_of_lt_pow (b:=2) nz hz
  omega

theorem wheel {b c d R A q t : ℕ} (qt : t*q=d)
    (bits : 2*b*c ≤ d-t) (test : A*(q-1) ≤ R*q) :
    2*b*c*A ≤ R*d := by
  have u : d-t=t*(q-1) := by rw [← qt,Nat.mul_sub, mul_one]
  calc
    _ ≤ (d-t)*A := Nat.mul_le_mul_right A bits
    _ = t*(A*(q-1)) := by rw [u]; ring
    _ ≤ t*(R*q) := Nat.mul_le_mul_left t test
    _ = R*d := by rw [← qt]; ring

theorem fee {n k c v y : ℝ} (nc : n ≤ c) (vp : 0 ≤ v) :
    n*v - (if k < n then y else 0) ≤ max (min k c*v) (c*v-y) := by
  split
  · exact le_max_of_le_right (sub_le_sub_right (mul_le_mul_of_nonneg_right nc vp) _)
  · rename_i h
    rw [sub_zero]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right (le_min (le_of_not_gt h) nc) vp)

theorem transfer {G h F g loss budget : ℝ} (prev : h ≤ G+F)
    (nn : 0 ≤ G) (fp : 0 ≤ F)
    (step : max 0 (h-F) - loss ≤ g)
    (paid : loss ≤ budget) :
    h-budget ≤ g+F ∧ max 0 (h-F) ≤ G ∧ max 0 (h-F) ≤ max 0 h := by
  exact ⟨by linarith [le_max_right 0 (h-F)], max_le nn (by linarith),
    max_le_max le_rfl (by linarith)⟩
#print axioms quotient
#print axioms wheel
#print axioms fee
#print axioms transfer
end FuturePair.OrderGroups
