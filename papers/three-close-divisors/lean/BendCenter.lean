import BendBoxes
namespace TripleBend
open Classical Real CapHistory Finset Filter
noncomputable section

/-- Target for each slot. The center may move arbitrarily. -/
def slotTarget (β C p ε T d b c : ℝ) (K M : ℕ) :=
  exp (-tripleCost β C p T + ε*log T) / √T *
    (exp (-|d / √T*K-c|) * exp (-(b*M)))

def cellGoal (β C p : ℝ) :=
  ∀ w, 0 < w → ∃ d b : ℝ, 0 < d ∧ 0 < b ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∃ (q : Slope) (r : Schedule) (c : ℝ), ∀ N, ∀ h : Middle T N,
        ∀ a ∈ slots T N, price (rule h q (r N) a) T w a.2.val slack a.1.val (padded 0).1 ≤
        slotTarget β C p ε T d b c a.1 a.2

def boxConstant (d b : ℝ) :=
  exp slack * spread (log 3) * spread d * spread b

lemma spreadScale {d T : ℝ} (p : 0 < d) (t : 1 ≤ T) :
    spread (d/√T) ≤ √T * spread d := by
  have i := one_le_sqrt.mpr t
  have q : 0 < √T := by linarith
  unfold spread
  field_simp
  nlinarith

theorem centerBound {β C p ε T d b c w : ℝ} {q : Slope} {r : Schedule}
    (hd : 0 < d) (hb : 0 < b) (ht : 1 ≤ T)
    (k : ∀ N, ∀ h : Middle T N, ∀ a ∈ slots T N,
        price (rule h q (r N) a) T w a.2.val slack a.1.val (padded 0).1 ≤
        slotTarget β C p ε T d b c a.1 a.2) :
    centerPrice T 0 w q r ≤ exp (-tripleCost β C p T + ε*log T) * boxConstant d b := by
  have t : 0 < T := by linarith
  let U := ⌊11/10*T⌋₊+1
  let A := exp (-tripleCost β C p T + ε*log T)
  have pos : 0 < A := exp_pos _
  have z := boxSum T (show 0 < d/√T by positivity) hb c U
  have l := mul_le_mul_of_nonneg_left z (show 0 ≤ A/√T by positivity)
  refine le_trans ?_ (l.trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [countPrice,mul_sum]
    split
    next h => exact sum_le_sum (k n h)
    exact sum_nonneg fun _ _ => by positivity
  have a := (exp_pos slack).le
  have y := (spreadPos (log_pos (by norm_num : (1:ℝ)<3))).le
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (spreadScale hd ht) (mul_nonneg a y)) (spreadPos hb).le)
    (show 0 ≤ A/√T by positivity)
  apply h.trans_eq
  unfold boxConstant
  change _ = A * _
  field_simp

theorem clocks {β C p : ℝ} (z : cellGoal β C p) : TimeGoal β C p := by
  intro w hw ε he
  obtain ⟨d,b,hd,hb,u⟩ := z w hw
  have a := half_pos he
  obtain ⟨R,g⟩ : ∃ R : ℝ, ∀ᶠ T : ℝ in atTop, R ≤ log T ∧
      log (boxConstant d b) ≤ ε/2*R := by
    exact ⟨log (boxConstant d b)/(ε/2), (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop _)).mono fun _ h => ⟨h,by rw [mul_div_cancel₀ _ a.ne']⟩⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),u (ε/2) a,g] with T ht h k
  obtain ⟨q,r,c,j⟩ := h
  refine ⟨0,q,r,le_rfl,by linarith,(centerBound hd hb ht j).trans ?_⟩
  have y := spreadPos (log_pos (by norm_num : (1:ℝ)<3))
  have u := spreadPos hd
  have v := spreadPos hb
  have s : 0 < boxConstant d b := by unfold boxConstant;positivity
  conv_lhs => rhs;rw [←exp_log s]
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith only [k.2,mul_le_mul_of_nonneg_left k.1 a.le])

end
end TripleBend
#print axioms TripleBend.clocks
