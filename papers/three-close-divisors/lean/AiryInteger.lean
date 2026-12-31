import AiryRemainder

/-! Integer certificates for sol d (a/b). The partial sum through n-1
and the first omitted term use the same positive denominator. -/
noncomputable section
open Real Finset
namespace AiryODE.Numeric

def den (b d : ℕ) : ℕ → ℕ
  | 0 => b^d
  | n+1 => den b d n * (b^3 * gap d n)

def partialNum (a : ℤ) (b d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (partialNum a b d n + a^(3*n+d)) * (↑(b^3 * gap d n : ℕ))

variable {b c : ℕ} {a l u : ℤ} {d n : ℕ}

theorem den_pos (p : 0 < b) (d n : ℕ) : 0 < den b d n := by
  induction n with
  | zero => rw [den];positivity
  | succ n ih => rw [den];exact mul_pos ih (mul_pos (by positivity) (gap_pos _ _))

theorem term_eq (a : ℤ) (b : ℕ) (d n : ℕ) :
    term d n (a/b) = (a:ℝ)^(3*n+d)/den b d n := by
  induction n with
  | zero => simp [term,coeff,den,div_pow]
  | succ n ih =>
    rw [term_step,ih,den,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,div_pow,
      show 3*(n+1)+d=3*n+d+3 by omega,pow_add (a:ℝ) (3*n+d)]
    ring

theorem partial_eq (a : ℤ) (p : 0 < b) (d n : ℕ) :
    ∑ i ∈ range n, term d i (a/b) = (partialNum a b d n:ℝ)/den b d n := by
  induction n with
  | zero => simp [partialNum]
  | succ n ih =>
    have v : (0:ℝ) < ↑(b^3 * gap d n : ℕ) := Nat.cast_pos.mpr
      (mul_pos (by positivity) (gap_pos _ _))
    rw [sum_range_succ,ih,term_eq a b,← add_div,partialNum,den,Int.cast_mul,Int.cast_add,
      Int.cast_pow,Int.cast_natCast,Nat.cast_mul (den b d n),mul_div_mul_right _ _ v.ne']

/-- All fields use exact integers. The last two comparisons include a
two-sided geometric bound, even at a negative argument. -/
def Check (a : ℤ) (b d n : ℕ) (l u : ℤ) (c : ℕ) : Prop :=
  0 < b ∧ 0 < c ∧ 2*|a|^3 ≤ (gap d n:ℤ)*(b:ℤ)^3 ∧
  l * den b d n ≤ (partialNum a b d n - 2*|a|^(3*n+d))*c ∧
  (partialNum a b d n + 2*|a|^(3*n+d))*c ≤ u * den b d n

instance : Decidable (Check a b d n l u c) := by unfold Check;infer_instance

theorem Check.enclose (v : Check a b d n l u c) :
    (l:ℝ)/c ≤ sol d (a/b) ∧ sol d (a/b) ≤ (u:ℝ)/c := by
  obtain ⟨bp,cp,e,e₁,e₂⟩ := v
  have pb : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have pc : 0 < (c:ℝ) := Nat.cast_pos.mpr cp
  have pd : (0:ℝ) < den b d n := Nat.cast_pos.mpr (den_pos bp _ _)
  have eq : 2*|(a:ℝ)/b|^3 ≤ gap d n := by
    rw [abs_div,abs_of_pos pb,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast e
  have h := abs_le.mp (remainder eq)
  rw [term_eq a b,partial_eq a bp,abs_div,abs_of_pos pd,abs_pow,← mul_div_assoc] at h
  have l' : (l:ℝ)/c ≤ ((partialNum a b d n:ℝ) - 2*|(a:ℝ)|^(3*n+d))/den b d n := by
    rw [div_le_div_iff₀ pc pd]
    exact_mod_cast e₁
  have u' : ((partialNum a b d n:ℝ) + 2*|(a:ℝ)|^(3*n+d))/den b d n ≤ (u:ℝ)/c := by
    rw [div_le_div_iff₀ pd pc]
    exact_mod_cast e₂
  rw [sub_div] at l'
  rw [add_div] at u'
  constructor <;> linarith only [h.1,h.2,l',u']

#print axioms term_eq
#print axioms partial_eq
#print axioms Check.enclose
end AiryODE.Numeric
