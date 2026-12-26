import FirstCurveExtreme

/-! The precise cluster interval, including two-sided estimates for its
right endpoint. The denominator in the harmonic bound may vanish. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}


lemma midpoint (st : twoStops (noOmission r) (r+1) a b) :
    (2^(r+1)*b+a)/(2^(r+1)+1) ≤ limsup (firstN (noOmission r)) atTop := by
  have p : StrictMono (mid (r+1)) := by
    intro i j lt
    exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right (by decide) lt)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right lt.le _))
  exact (here (unit r) ⟨mid (r+1),p,st.2⟩).2

lemma upper (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    (a+b) * limsup (firstN (noOmission r)) atTop ≤ 2*a*b := by
  have pos : 0 ≤ b := ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun m _ =>
    (DyadicEdge.in_avg (g:=fun j => noOmission r (2*j+1)) (show 0 < (2:ℕ)^m by positivity)
      (fun j _ => unit r j)).1)
  have ab := (NoHit.limits_order br).2
  rcases (show 0 ≤ a+b by linarith only [pos,ab]).eq_or_lt with z|p
  · rw [← z,zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (pos.trans ab)) pos
  refine le_of_forall_pos_le_add fun ε ep => ?_
  obtain ⟨B,l,s⟩ := (NoHit.small (div_pos ep p)).exists
  have cy := common_cycle B
  have u := mul_le_mul_of_nonneg_left (below_peak l cy br lim) p.le
  linarith only [u,harmonic l cy br pos,(lt_div_iff₀ p).mp s]

theorem answer : FirstCurveStatement.conclusion := by
  intro r
  obtain ⟨a,b,ha,hb,c⟩ := NoHit.exists_limits r
  obtain ⟨d,st,iff0⟩ := Stopping.fail_pair ha hb c
  have lo := minimum c st.1
  have lower := midpoint st
  refine ⟨a,b,_,d,st.1,lo,rfl,?_,lower,upper c st.1,?_,?_⟩
  · constructor
    · intro lt
      by_contra ne
      obtain ⟨y,lim⟩ := iff0.mpr ne
      rw [← lo,lim.liminf_eq,lim.limsup_eq] at lt
      exact lt_irrefl _ lt
    intro obs
    have gap := Stopping.strict c ((NoHit.finite_iff c).mpr obs)
    refine lt_of_lt_of_le ?_ lower
    rw [lt_div_iff₀ (by positivity)]
    linarith only [gap]
  · intro x
    rw [interval (unit r),lo]
  intro B T low cy
  exact ⟨(c B T low cy).2.2.1,(c B T low cy).2.2.2,
    above_peak low cy c st.1,below_peak low cy c st.1⟩

end
end FirstCurve

#print axioms FirstCurve.answer
