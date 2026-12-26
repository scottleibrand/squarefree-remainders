import PairStepStatement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! With q = p^(2r), the univariate trace polynomial permits
multiplicity √q - 6p. The scale below gives a uniform surplus
of at most 16√q in each fiber. -/
namespace PairStep
open Filter Finset

theorem trace_power : trace_formula := by
  intro p _ r hr x
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank _ (by omega),
    Nat.card_eq_fintype_card,ZMod.card]

lemma dimensions {p D S m I : ℕ} (pp : 0 < p) (dp : 0 < D)
    (hs : S*p=D) (hi : I*p=D^2) (hm : m + 6*p = D) :
    m * (I+S+3*m)<D^2*S := by
  have sd : S ≤ D := hs ▸ Nat.le_mul_of_pos_right S pp
  have md : m ≤ D := by omega
  have b : m*(S+3*m) ≤ D*(4*D) :=
    Nat.mul_le_mul md (by omega)
  have a : (m+6*p)*I = D^2*S := by
    rw [hm]
    calc
      D*I = S*(I*p) := by rw [← hs]; ring
      _ = _ := by rw [hi,mul_comm]
  have g : 6*p*I = 6*D^2 := by rw [← hi];ring
  rw [add_mul,g] at a
  rw [← a,add_assoc,mul_add]
  exact Nat.add_lt_add_left (b.trans_lt (by nlinarith [sq_pos_of_pos dp])) _

lemma surplus {p D S m N : ℕ} (pp : 0 < p) (hd : 12*p ≤ D)
    (hs : S*p=D) (hm : m+6*p=D) (hn : m*N ≤ D^2*S+2*D^2) :
    (N:ℝ) ≤ (D:ℝ)^2/p+16*D := by
  have hp : (0:ℝ) < p := by exact_mod_cast pp
  have pos : 0 < m := by omega
  have twice : D ≤ 2*m := by omega
  have a : N*p ≤ D^2+16*D*p := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      m*(N*p) = m*N*p := by ring
      _ ≤ (D^2*S+2*D^2)*p := Nat.mul_le_mul_right _ hn
      _ = m*D^2 + 8*p*D*D := by
        calc
          _ = D^2*(S*p)+2*D^2*p := by ring
          _ = _ := by rw [hs,← hm];ring
      _ ≤ m*D^2 + 8*p*D*(2*m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ twice) _
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact_mod_cast a

theorem scale_choice : scales := by
  intro p hp
  have pp : 0 < p := by omega
  refine ⟨16,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (12*p)] with r hr
  have big : 12*p ≤ p^r :=
    hr.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.le r))
  let S := p^(r-1)
  let m := p^r-6*p
  have hs : S*p=p^r := by unfold S; rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hi : p^(2*r-1)*p=(p^r)^2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega),← pow_mul,mul_comm r]
  have hm : m+6*p=p^r := Nat.sub_add_cancel (by omega)
  rw [mul_comm 2 r,pow_mul,pow_mul]
  refine ⟨S,m,by unfold S;positivity,by omega,?_,?_,?_⟩
  · exact le_trans (by omega : m ≤ p^r) (Nat.le_self_pow (by decide) _)
  · rw [mul_comm r 2]
    exact dimensions pp (by positivity) hs hi hm
  intro N hN
  simpa using surplus pp big hs hm hN

#print axioms trace_power
#print axioms scale_choice
end PairStep
