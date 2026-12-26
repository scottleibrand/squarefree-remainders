import DigitDPTrace

/-! Even the sets omitting the top bit suffice to absorb all the edge
terms. This step avoids dividing a whole-layer error by a tiny viable
proportion. -/
namespace DigitDP
open Finset BinaryLayer DigitDPStatement LayerStatement
open scoped Classical
noncomputable section
variable {h k n j : ℕ} {η : ℝ}

lemma choose_grows (lo : j ≤ k) (fit : k ≤ h/2) : h.choose j ≤ h.choose k := by
  induction k,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_lower (lo : j ≤ k) (hi : k+j ≤ h) : h.choose j ≤ h.choose k := by
  by_cases split : k ≤ h/2
  · exact choose_grows lo split
  rw [← Nat.choose_symm (by omega : k ≤ h)]
  exact choose_grows (by omega) (by omega)

lemma enough (low : 2^h ≤ n) (a : j ≤ k) (b : k+j+1 ≤ h) :
    h^j ≤ 2^j*j.factorial*(trials h k n).card := by
  have inc : layer (h-1) k ⊆ trials h k n := by
    intro s hs
    obtain ⟨sub,len⟩ := layer_mem.mp hs
    have u := small_value sub
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at u
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨sub.trans (slots_mono (by omega)),len⟩,u.trans_le low⟩
  have ct : (h-1).choose j ≤ (trials h k n).card :=
    (choose_lower a (by omega)).trans ((layer_card (h-1) k).ge.trans (card_le_card inc))
  have d := Nat.pow_sub_le_descFactorial (h-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h),Nat.descFactorial_eq_factorial_mul_choose] at d
  have p := Nat.pow_le_pow_left (by omega : h ≤ 2*(h-j)) j
  rw [mul_pow] at p
  rw [mul_assoc]
  exact p.trans (Nat.mul_le_mul_left _ (d.trans (Nat.mul_le_mul_left _ ct)))

lemma room (j : ℕ) (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ h k n : ℕ, 2^h ≤ n → K ≤ k → k+K ≤ h →
      0 < (trials h k n).card ∧ (h+1:ℝ)*(h:ℝ)^j ≤ η*(trials h k n).card := by
  let C : ℕ := 2^(j+2)*(j+2).factorial
  obtain ⟨N,g⟩ := exists_nat_gt (2*(C:ℝ)/η)
  refine ⟨N+j+3,by omega,?_⟩
  intro h k n low a b
  have hp : 0 < h := by omega
  have ct : h^(j+2) ≤ C*(trials h k n).card :=
    enough low (by omega) (by omega)
  have p := Nat.pos_of_mul_pos_left ((pow_pos hp (j+2)).trans_le ct)
  refine ⟨p,?_⟩
  have cost : 2*(C:ℝ) ≤ (h:ℝ)*η := (div_le_iff₀ ep).mp
    (g.le.trans (by exact_mod_cast show N ≤ h by omega))
  have u : (h:ℝ)^(j+2) ≤ (C:ℝ)*(trials h k n).card := by exact_mod_cast ct
  have a : (h:ℝ)+1 ≤ 2*h := by exact_mod_cast (show h+1 ≤ 2*h by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < h)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (h:ℝ)^j)) (by positivity : 0 ≤ (h:ℝ))).trans ?_
  have z := mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) (trials h k n).card)
  rw [pow_add] at u
  linarith only [u,z]

theorem uniform : distribution := by
  intro M _ odd η ep
  have dp : 0 < η/2 := by positivity
  obtain ⟨j,_,ok⟩ := modular odd dp
  obtain ⟨K,p,c⟩ := room j dp
  refine ⟨K,p,?_⟩
  intro h k n lo a b
  obtain ⟨v,f⟩ := c h k n lo a b
  exact ⟨v,fun P => (total_rate (by omega) dp ok P k n f v).trans_eq (by ring)⟩

#print axioms uniform
end
end DigitDP
