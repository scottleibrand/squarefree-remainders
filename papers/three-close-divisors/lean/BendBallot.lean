import BendStep

/-! Exact straight entrance. For n+1 uncharged exponential steps, n
interior arrivals remain after fixing the terminal height. -/

noncomputable section
open MeasureTheory Real Set
namespace AiryODE.Bend
variable {s y : ℝ} {f : ℝ → ℝ}

def ordered (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun y => (y+s)*(((n:ℝ)+2)*s+y)^n / (n+1).factorial

theorem ordered_cont (s : ℝ) (n : ℕ) : Continuous (ordered s n) := by
  cases n <;> rw [ordered] <;> fun_prop

theorem ordered_deriv (s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => t*(((n:ℝ)+2)*s+t)^(n+1)/(n+2).factorial)
      (ordered s (n+1) x) x := by
  have p := ((hasDerivAt_id' x).mul
    (((hasDerivAt_id' x).const_add (((n:ℝ)+2)*s)).pow (n+1))).div_const
      ((n+2).factorial:ℝ)
  convert p using 1
  simp only [ordered,Pi.pow_apply,Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,pow_succ,
    Nat.factorial_succ (n+1),Nat.cast_mul]
  field_simp
  ring

theorem ordered_int (hs : 0 < s) (hy : 0 ≤ y) (n : ℕ) :
    (∫ x in Icc 0 (y+s), ordered s n x) = ordered s (n+1) y := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : 0 ≤ y+s)]
  cases n with
  | zero => simp [ordered]
  | succ n =>
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ordered_deriv s n x) ((ordered_cont _ _).intervalIntegrable _ _)]
    rw [ordered]
    simp only [zero_mul,zero_div,sub_zero,Nat.cast_succ]
    rw [show ((n:ℝ)+2)*s+(y+s)=((n:ℝ)+1+2)*s+y by ring]

/-- The density at y≥0 from zero after n+1 steps, with every partial sum
nonnegative. No conditioning divisor is used. -/
def entrance (s : ℝ) (n : ℕ) (y : ℝ) :=
  ordered s n y * ((s⁻¹)^(n+1) * exp (-(s⁻¹*(((n:ℝ)+1)*s+y))))

theorem entrance_meas (s : ℝ) (n : ℕ) : Measurable (entrance s n) :=
  ((ordered_cont _ _).mul (by fun_prop)).measurable

theorem entrance_pos (hs : 0 < s) (hy : 0 ≤ y) (n : ℕ) : 0 < entrance s n y := by
  unfold entrance
  cases n <;> rw [ordered] <;> positivity

theorem entrance_first (hs : 0 < s) (hy : 0 ≤ y) :
    transition s 0 y = entrance s 0 y := by
  rw [transition,ite_eq_left (by linarith),entrance,ordered,pdf]
  simp only [Nat.cast_zero,zero_add,one_mul,sub_zero,pow_one,add_comm s y]

theorem entrance_send (hs : 0 < s) (hy : 0 ≤ y) (n : ℕ) :
    send s (entrance s n) y = entrance s (n+1) y := by
  rw [send_eq,entrance,← ordered_int hs hy,← integral_mul_const]
  congr 1
  funext x
  simp only [entrance,pdf,Nat.cast_succ,pow_succ _ (n+1)]
  rw [show ∀ a b c d e : ℝ, a*(b*c)*(d*e)=a*(b*d*(c*e)) from by intros;ring,
    ← exp_add]
  congr 4
  ring

theorem entrance_int (hs : 0 < s) (n : ℕ) : IntegrableOn (entrance s n) (Ici 0) := by
  induction n with
  | zero =>
    exact (integrable_of_integral_eq_one (transition_mass hs 0)).integrableOn.congr
      (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ici) fun _ hy =>
        entrance_first hs hy)
  | succ n ih =>
    exact (send_int hs (entrance_meas _ _) ih).integrableOn.congr
      (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ici) fun _ hy =>
        entrance_send hs hy n)

def straight (s : ℝ) (n : ℕ) (f : ℝ → ℝ) := (step s 0)^[n] f 0

theorem ballot (hs : 0 < s) (hf : Reward f) (n : ℕ) :
    straight s (n+1) f = ∫ y in Ici 0, entrance s n y * f y := by
  induction n generalizing f with
  | zero =>
    rw [straight,Function.iterate_one,step_density hs hf.meas le_rfl]
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    simp [entrance_first hs hy]
  | succ n ih =>
    rw [straight,Function.iterate_succ_apply,← straight,
      ih (hf.step hs le_rfl),transfer hs (entrance_meas _ _) (entrance_int hs n) le_rfl hf]
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    simp [entrance_send hs hy]

#print axioms ordered_int
#print axioms entrance_send
#print axioms entrance_int
#print axioms ballot
end AiryODE.Bend
