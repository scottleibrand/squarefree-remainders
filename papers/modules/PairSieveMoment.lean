import PairSieveStatement

/-! The square-sieve weights are nonnegative even when a tested
integer is negative. On an actual represented point each summand
is exactly one. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section

abbrev Site := (ℕ × ℕ) × (ℕ × ℕ)
def sites (L K : ℕ) : Finset Site := (range L ×ˢ range L) ×ˢ (range K ×ˢ range K)

def score (P : Finset ℕ) (h : ℕ) (t v j : ℤ) : ℝ :=
  if weight h t v j then (∑ p ∈ P, quad p h * quad p (j*v^2+t))^2 else 0

def value (P : Finset ℕ) (h : ℕ) (t : ℤ) (x : Site) : ℝ :=
  score P h t ((x.1.1:ℤ)-x.1.2) ((x.2.1:ℤ)-x.2.2)

variable {p h u L K : ℕ} {P : Finset ℕ} {t v j : ℤ}

theorem quad_abs (pr : p.Prime) (x : ℤ) : |quad p x| ≤ 1 := by
  have : Fact p.Prime := ⟨pr⟩
  rw [quad,dite_eq_left pr]
  change |((quadraticChar (ZMod p) x:ℤ):ℝ)| ≤ 1
  by_cases z : (x:ZMod p)=0
  · rw [quadraticChar_eq_zero_iff.mpr z]
    norm_num
  rcases sq_eq_one_iff.mp (quadraticChar_sq_one z) with h|h <;> rw [h] <;> norm_num

theorem quad_hit (aux : Aux h p t) (nd : ¬p ∣ u) :
    quad p h * quad p ((u:ℤ)^2*h) = 1 := by
  have pr := aux.1
  have : Fact p.Prime := ⟨pr⟩
  have pn : (u:ZMod p) ≠ 0 := fun z => nd ((ZMod.natCast_eq_zero_iff u p).mp z)
  have hn : (h:ZMod p) ≠ 0 := fun z => aux.2.2.1 ((ZMod.natCast_eq_zero_iff h p).mp z)
  rw [quad,quad,dite_eq_left pr,dite_eq_left pr]
  change ((quadraticChar (ZMod p) ((h:ℤ):ZMod p):ℤ):ℝ) *
    ((quadraticChar (ZMod p) (((u:ℤ)^2*h:ℤ):ZMod p):ℤ):ℝ)=1
  push_cast
  rw [map_mul,quadraticChar_sq_one' pn,one_mul,← Int.cast_mul,← sq,
    quadraticChar_sq_one hn,Int.cast_one]

theorem value_nn (P : Finset ℕ) (h : ℕ) (t : ℤ) (x : Site) : 0 ≤ value P h t x := by
  unfold value score
  split <;> positivity

theorem exact_score (pr : u.Prime) (wt : weight h t v j)
    (eq : j*v^2+t=(u:ℤ)^2*h) (aux : ∀ p ∈ P, Aux h p t ∧ p < u) :
    score P h t v j = (P.card:ℝ)^2 := by
  rw [score,ite_eq_left wt,eq]
  have one : ∀ p ∈ P, quad p h * quad p ((u:ℤ)^2*h) = 1 := by
    intro p m
    obtain ⟨a,l⟩ := aux p m
    apply quad_hit a
    intro dv
    exact l.ne (((Nat.dvd_prime pr).mp dv).resolve_left a.1.ne_one)
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]

private theorem score_sum (P : Finset ℕ) (h : ℕ) (t v j : ℤ) :
    score P h t v j = ∑ p ∈ P, ∑ q ∈ P, quad p h * quad q h * term h p q t v j := by
  by_cases wt : weight h t v j
  · simp only [score,term,ite_eq_left wt,sq,sum_mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intros
    ring
  simp [score,term,wt]

theorem moment (P : Finset ℕ) (h : ℕ) (t : ℤ) (L K : ℕ) :
    ∑ x ∈ sites L K, value P h t x =
      ∑ p ∈ P, ∑ q ∈ P, quad p h * quad q h * tent h p q t L K := by
  simp only [value,score_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [sites,sum_product,tent,mul_sum]

end
end PairSieve
