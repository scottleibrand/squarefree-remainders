import CapWhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace CapHistory
open Real Filter
open scoped Topology
noncomputable section

def tripleCost (β C p T : ℝ) := β*T + C*T^((1:ℝ)/3) + p*log T

def TimeGoal (β C p : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∃ (t : ℝ) (s : Slope) (r : Schedule), 0 ≤ t ∧ t ≤ T/100 ∧
      centerPrice T t w s r ≤ exp (-tripleCost β C p T + ε * log T)

lemma chargeMono {β C p T U : ℝ} (hb : 0 ≤ β) (hc : 0 ≤ C) (hp : 0 ≤ p)
    (ht : 0 < T) (h : T ≤ U) : tripleCost β C p T ≤ tripleCost β C p U := by
  unfold tripleCost
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h hb)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow ht.le h (by norm_num)) hc))
    (mul_le_mul_of_nonneg_left (log_le_log ht h) hp)

lemma chargeRate (β C p : ℝ) :
    Tendsto (fun T => tripleCost β C p T / T) atTop (𝓝 β) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul C
  have g := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.const_mul p
  simp only [rpow_one] at g
  have a := ((tendsto_const_nhds (x:=β)).add h).add g
  rw [mul_zero,mul_zero,add_zero,add_zero] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  dsimp only [tripleCost]
  rw [show -(2/3:ℝ) = 1/3-1 by norm_num,rpow_sub ht,rpow_one]
  field_simp

lemma tailAbsorbed {β : ℝ} (hb : β < 1/400) (C p : ℝ) :
    ∀ᶠ T : ℝ in atTop, tripleCost β C p T ≤ T/400 := by
  filter_upwards [(chargeRate β C p).eventually (gt_mem_nhds hb),
    eventually_gt_atTop (0:ℝ)] with T ht pos
  have h := (div_lt_iff₀ pos).mp (show tripleCost β C p T / T < 1/400 from ht)
  linarith

/-- Includes the exact change in horizon to log (2 log N) and the
complete two count tails. Only the time estimate is assumed. -/
theorem upperFromTime {β C p : ℝ} (hb : 0 ≤ β) (lt : β < 1/400)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (h : TimeGoal β C p) :
    PowerBoxes.Upper (fun N => tripleCost β C p (log (log N))) (fun N => log (log (log N))) := by
  intro W hw ε he
  have l : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lt' := tendsto_log_atTop.comp l
  have lu : Tendsto (fun N : ℕ => log (2*log N)) atTop atTop :=
    tendsto_log_atTop.comp (l.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have pos : 0 < ε/4 := by positivity
  have half : 0 < ε/2 := by positivity
  filter_upwards [lu.eventually (h (W/5) (by positivity) (ε/4) pos),
    lu.eventually (tailAbsorbed lt C p),lu.eventually (eventually_ge_atTop 10),
    l.eventually (eventually_gt_atTop 0),lt'.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp lt').eventually
      (eventually_ge_atTop ((log 6+3/2)/(ε/2)))] with N price ta big npos tge cost
  let T := log (log N)
  let U := log (2*log N)
  obtain ⟨t,s,r,t0,ts,pr⟩ := price
  change 0 < log N at npos
  change 10 ≤ U at big
  change 2 ≤ T at tge
  change tripleCost β C p U ≤ U / 400 at ta
  change (log 6+3/2)/(ε/2) ≤ log T at cost
  have tp : 0 < T := by linarith
  have tl : T ≤ U := log_le_log npos (by linarith)
  have us : U ≤ T^2 := by
    have sq : 2*T ≤ T^2 := by nlinarith
    have e : U = log 2 + T := log_mul (by norm_num) npos.ne'
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logu : log U ≤ 2*log T := by
    simpa using log_le_log (tp.trans_le tl) us
  intro P a b F fam
  have start := one_le_exp_iff.mpr t0
  have hl : exp t ≤ 2 * log N := by
    rw [← le_log_iff_exp_le (by positivity)]
    change t ≤ U
    change t ≤ U/100 at ts
    linarith
  have u := boxesBound start hl big (by rw [log_exp];exact ts)
    (by positivity : 0 < W/5) (by linarith) s r fam
  rw [log_exp] at u
  let B := -tripleCost β C p T + ε/2*log T
  have dif := chargeMono hb hc hp tp tl
  have p1 : centerPrice U t (W/5) s r ≤ exp B := by
    apply pr.trans
    apply exp_le_exp.mpr
    change -tripleCost β C p U + ε/4 * log U ≤ B
    unfold B
    linarith [mul_le_mul_of_nonneg_left logu pos.le]
  have p2 : exp (-U/400) ≤ exp B := by
    apply exp_le_exp.mpr
    unfold B
    linarith [mul_nonneg half.le (log_nonneg (show 1 ≤ T by linarith))]
  apply u.trans
  have z : centerPrice U t (W/5) s r + 2*exp (-U/400) ≤ 3*exp B := by linarith
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*log N * exp (3/2))).trans
  have step : log 6+3/2+B ≤ -tripleCost β C p T + ε*log T := by
    unfold B
    linarith [(div_le_iff₀ half).mp cost]
  have e := exp_le_exp.mpr step
  rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<6)] at e
  convert mul_le_mul_of_nonneg_left e npos.le using 1
  ring

end
end CapHistory
#print axioms CapHistory.chargeRate
#print axioms CapHistory.upperFromTime
