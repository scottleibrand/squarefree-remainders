import TangentSwap
namespace Tangent
open Real MeasureTheory Set
noncomputable section

abbrev Wall := ℕ → ℝ

/-- For the triple upper bound the terminal score is a soft penalty at the
last arrival averaged over any later, unrestricted waiting times. -/
structure EndLaw (v η : ℝ) (V : ℝ → ℝ) : Prop where
  gap : η < v
  pos : 0 ≤ η
  nn : ∀ x, 0 ≤ V x
  slow : ∀ x z, 0 ≤ z → V x * exp (-(v+η)*z) ≤ V (x+z)
  fast : ∀ x z, 0 ≤ z → V (x+z) ≤ V x * exp (-(v-η)*z)

variable {v η : ℝ} {V : ℝ → ℝ}

namespace EndLaw
variable (h : EndLaw v η V)
include h

lemma decrease : Antitone V := by
  intro x y z
  have a := h.fast x _ (sub_nonneg.mpr z)
  rw [add_sub_cancel] at a
  exact a.trans (mul_le_of_le_one_right (h.nn _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr h.gap.le)) (sub_nonneg.mpr z))))

lemma env : Envelope (-(v-η)) V := by
  refine ⟨h.nn,h.decrease.measurable,fun a => ?_⟩
  refine ⟨V a * exp ((v-η)*a),mul_nonneg (h.nn _) (exp_pos _).le,fun x hx => ?_⟩
  have c := h.fast a _ (sub_nonneg.mpr hx)
  rw [add_sub_cancel] at c
  rw [mul_assoc,← exp_add,show (v-η)*a + -(v-η)*x = -(v-η)*(x-a) by ring]
  exact c

lemma endCost (x : ℝ) : V x ≤ (v+η) * ∫ y in Ioi x, V y := by
  have hp : 0 < v+η := by linarith [h.gap,h.pos]
  have hn := neg_lt_zero.mpr hp
  have iv := shiftTailInt (h.env.tail (by linarith [h.gap])) x 0
  have le := setIntegral_mono_on ((integrableOn_exp_mul_Ioi hn 0).const_mul (V x)) iv
    measurableSet_Ioi (fun y hy => h.slow _ y (le_of_lt hy))
  rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,exp_zero,neg_div_neg_eq] at le
  rw [shiftIoi V x x,sub_self]
  apply le_trans _ (mul_le_mul_of_nonneg_left le hp.le)
  field_simp
  exact le_rfl

lemma down : -(v-η) < 0 := by linarith [h.gap]
lemma up : 0 < (v-η)/2 := by linarith [h.gap]
lemma room : (v-η)/2 + -(v-η) < 0 := by linarith [h.gap]
end EndLaw

/-- Arrival indices start at zero. The last of n+1 arrivals is n.
The lower limit t only enters through the first prefix. -/
def past (b : Wall) (t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => if t ≤ x then 1 else 0
  | j+1 => before (b j) (past b t j)

def future (b : Wall) (V : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,_ => V
  | n+1,j => after (b (j+1)) (future b V n (j+1))

def suffix (b : Wall) (V : ℝ → ℝ) (n j : ℕ) := future b V (n-j) j

variable (b : Wall) (t : ℝ)

lemma pastEnv {r : ℝ} (hr : 0 < r) (j : ℕ) : Envelope r (past b t j) := by
  induction j with
  | zero =>
    rw [past]
    refine ⟨fun _ => by split <;> simp,Measurable.ite
      (measurableSet_le measurable_const measurable_id') measurable_const measurable_const,
      fun a => ⟨exp (-(r*a)),(exp_pos _).le,fun x hx => ?_⟩⟩
    rw [← exp_add]
    split
    · exact one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hx hr.le])
    exact (exp_pos _).le
  | succ j ih => rw [past]; exact ih.left hr _

lemma pastMono (j : ℕ) : Monotone (past b t j) := by
  cases j with
  | zero =>
    intro x y h
    simp only [past]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  | succ j =>
    rw [past]
    exact (pastEnv b t zero_lt_one j).beforeMono _

lemma futureEnv (h : EndLaw v η V) (n j : ℕ) :
    Envelope (-(v-η)) (future b V n j) := by
  induction n generalizing j with
  | zero => exact h.env
  | succ n ih => rw [future];exact (ih _).right h.down _

lemma suffixEnv (h : EndLaw v η V) (n j : ℕ) :
    Envelope (-(v-η)) (suffix b V n j) := futureEnv b h _ _

lemma suffixStep (V : ℝ → ℝ) {i n : ℕ} (hi : i < n) :
    suffix b V n i = after (b (i+1)) (suffix b V n (i+1)) := by
  unfold suffix
  rw [show n-i = n-(i+1)+1 by omega,future]

@[simp] lemma suffixEnd (V : ℝ → ℝ) (n : ℕ) : suffix b V n n = V := by simp [suffix,future]

def Z (V : ℝ → ℝ) (n : ℕ) := ∫ y in Ioi (b n), past b t n y * V y

lemma zAt (h : EndLaw v η V) (n i : ℕ) (hi : i ≤ n) :
    (∫ y in Ioi (b i), past b t i y * suffix b V n i y) = Z b t V n := by
  induction hi using Nat.decreasingInduction with
  | self => rw [suffixEnd,Z]
  | of_succ i hi ih =>
    rw [suffixStep b V hi,swap (pastEnv b t h.up i) (suffixEnv b h n (i+1)) h.down h.room]
    exact ih

lemma zNN (h : EndLaw v η V) (n : ℕ) : 0 ≤ Z b t V n :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg
    ((pastEnv b t h.up n).nn _) (h.nn _)

end
end Tangent
#print axioms Tangent.EndLaw.endCost
#print axioms Tangent.zAt
