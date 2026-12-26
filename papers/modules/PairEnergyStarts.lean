import PairEnergyStartsEmbed

/-! A single integer cannot occur in the windows of two distinct
reduced fractions f/l. Cross multiplication is sufficient. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z l f d x y l' f' d' : ℕ}

lemma denominator (gap : 8*Q^2*Z < q) (hi : l ≤ 2*Q) (hi' : l' ≤ 2*Q) :
    l*l'*Z < q := by
  have b := Nat.mul_le_mul_right Z (Nat.mul_le_mul hi hi')
  linarith only [b,gap,show 0 ≤ Q^2*Z by omega]

lemma start_window (lo : Q < l) (dd : d < Z) (q f : ℕ) :
    f*q ≤ l*start q l f d ∧ l*start q l f d < f*q+l*Z := by
  obtain ⟨a,b⟩ := start_bounds (by omega : 0 < l) q f d
  have m : l*(d+1) ≤ l*Z := Nat.mul_le_mul_left l (Nat.succ_le_of_lt dd)
  constructor <;> omega

lemma start_lt (gap : 8*Q^2*Z < q) (lo : Q < l) (hi : l ≤ 2*Q)
    (fl : f < l) (dd : d < Z) : start q l f d < q := by
  have h := denominator gap hi (show 1 ≤ 2*Q by omega)
  have u := Nat.mul_le_mul_right q (Nat.succ_le_of_lt fl)
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  linarith only [h,u,(start_window lo dd q f).2]

lemma compare_start (gap : 8*Q^2*Z < q) (lo : Q < l) (hi : l ≤ 2*Q) (dd : d < Z)
    (lo' : Q < l') (hi' : l' ≤ 2*Q) (dd' : d' < Z)
    (eq : start q l f d = start q l' f' d') : f*l' ≤ f'*l := by
  by_contra! h
  have lhs := (start_window lo dd q f).1
  rw [eq] at lhs
  have rhs := (start_window lo' dd' q f').2
  linarith only [Nat.mul_le_mul_right q (Nat.succ_le_of_lt h),
    Nat.mul_le_mul_right l' lhs, Nat.mul_lt_mul_of_pos_right rhs (by omega : 0 < l),
    denominator gap hi hi']

lemma start_inj (gap : 8*Q^2*Z < q) (lo : Q < l) (hi : l ≤ 2*Q)
    (cf : l.Coprime f) (dd : d < Z) (lo' : Q < l') (hi' : l' ≤ 2*Q)
    (cf' : l'.Coprime f') (dd' : d' < Z)
    (eq : start q l f d = start q l' f' d') : l = l' ∧ f = f' ∧ d = d' := by
  have ratio := le_antisymm (compare_start gap lo hi dd lo' hi' dd' eq)
    (compare_start gap lo' hi' dd' lo hi dd eq.symm)
  have dvd : l ∣ f*l' := by rw [ratio]; exact dvd_mul_left ..
  have dvd' : l' ∣ f'*l := by rw [← ratio]; exact dvd_mul_left ..
  have e := Nat.dvd_antisymm (cf.dvd_of_dvd_mul_left dvd)
    (cf'.dvd_of_dvd_mul_left dvd')
  subst l'
  have hff := Nat.mul_right_cancel (by omega : 0 < l) ratio
  subst f'
  rw [start,start] at eq
  exact ⟨rfl,rfl,Nat.add_left_cancel eq⟩

#print axioms start_lt
#print axioms start_inj
end
end PairEnergy
