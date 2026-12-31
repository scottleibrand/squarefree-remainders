import CapTransport
namespace CapHistory.Model
open MeasureTheory Real StefGeom TripleCap Set AiryClock Filter PowerGate
noncomputable section
variable (M : Model)

def floorPay (T : ℝ) (n : ℕ) (x : State) :=
  amp x * (exp ((log (M.val n x)-T)/8)/30)

lemma positiveFloor (T : ℝ) (n : ℕ) (x : State) : 0 < M.floorPay T n x := by
  unfold floorPay amp; positivity

lemma conserved (T : ℝ) (n : ℕ) (x : State) (s y : ℝ) (h : x.1+(n+1) = M.horizon) :
    M.floorPay T n (M.step x s y) = M.floorPay T (n+1) x := by
  have e : M.remaining x = n := by unfold remaining; omega
  have childVal : M.val n (M.step x s y) = M.val n (record x y) := rfl
  have a : 0 < M.val n (record x y) := M.positiveG _ _
  have b : 0 < M.val (n+1) x := M.positiveG _ _
  unfold floorPay
  rw [ampStep,childVal,gain,M.relEq,e,log_div (by positivity) b.ne',
    log_mul (by norm_num) a.ne']
  rw [mul_assoc,← mul_div_assoc,← exp_add]
  ring_nf

lemma terminal (T : ℝ) (x : State) (hx : x.2.2.1 ≤ T) :
    M.floorPay T 0 x ≤ value M.search x := by
  let A := M.Z x M.K
  let t := exp x.2.2.1
  have ht : 0 < t := exp_pos _
  have c : IsCompact A := M.sets x _
  have hw : 0 < length A := M.positiveG x 0
  have v : 0 ≤ moment A/t^3 :=
    div_nonneg (integral_nonneg (fun y => sq_nonneg y)) (by positivity)
  have m : (length A/t)^3/12 ≤ moment A/t^3 := by
    have a := minMoment c.measurableSet c.measure_lt_top.ne
      (ContinuousOn.integrableOn_compact c (by fun_prop))
    rw [div_pow,div_right_comm]
    exact div_le_div_of_nonneg_right a (by positivity)
  have z := Stef.terminal _ _ (1/8) (div_pos hw ht) m (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by positivity),Real.rpow_def_of_pos (div_pos hw ht),
    log_div hw.ne' ht.ne',show log t = x.2.2.1 from log_exp _] at z
  have e : exp ((log (length A) - T)/8)/30 ≤ 1 + 63/50*(moment A/t^3) := by
    have g := exp_le_exp.mpr (show (log (length A)-T)/8 ≤
        (log (length A)-x.2.2.1)*(1/8) by linarith)
    linarith
  change amp x * (exp ((log (length A)-T)/8)/30) ≤ amp x + amp x * (63/50*(moment A/t^3))
  nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ amp x from (exp_pos _).le)]
end
end CapHistory.Model
#print axioms CapHistory.Model.conserved
#print axioms CapHistory.Model.terminal
