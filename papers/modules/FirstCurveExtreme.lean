import FirstCurveInterval
import FirstCurveEnvelope

/-! Complete heights attain the lower endpoint. A finite maximizing
grid point provides a lower bound for the upper endpoint. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}


lemma unit (r : ℕ) : Stopping.unit (noOmission r) := fun _ => NoHit.unit _

lemma minimum (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    liminf (firstN (noOmission r)) atTop = b := by
  have x : cluster (firstN (noOmission r)) b :=
    ⟨fun h => 2^h,pow_right_strictMono₀ (by decide),lim⟩
  obtain ⟨up,lo⟩ := bounds (unit r)
  refine le_antisymm (here (unit r) x).1
    ((le_liminf_iff' up.isCoboundedUnder_ge lo).mpr ?_)
  intro y l
  have p := half_pos (sub_pos.mpr l)
  obtain ⟨B,low,small⟩ := (NoHit.small p).exists
  have cy := common_cycle B
  filter_upwards [span (control low cy p br lim)] with N c
  linarith only [small,c.1,(br B _ low cy).2.2.2]

lemma above_peak (low : 2 ≤ B) (cy : cycle B T) (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    peak B T r ≤ limsup (firstN (noOmission r)) atTop := by
  obtain ⟨up,lo⟩ := bounds (unit r)
  obtain ⟨m,le,x⟩ := attained B T r
  refine (le_limsup_iff' lo.isCoboundedUnder_le up).mpr ?_
  intro y z
  refine frequently_atTop.mpr ?_
  intro K
  have big : Tendsto (fun h : ℕ => (2:ℕ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨h,c,s,l⟩ := ((control low cy (sub_pos.mpr z) br lim).and
    ((big.eventually (eventually_ge_atTop K)).and (eventually_ge_atTop ((r+1)*T)))).exists
  let w := h-(r+1)*T
  let N := 2^(h+1)-m*2^w
  have e : h=w+(r+1)*T := (Nat.sub_add_cancel l).symm
  have size : m*2^w ≤ 2^h := (Nat.mul_le_mul_right (2^w) le).trans_eq
    (by rw [count,← pow_add,Nat.add_comm _ w,← e])
  have start : 2^h ≤ N := by unfold N;rw [pow_succ];omega
  have stop : N+(m*2^w+0) = 2^(h+1) := by unfold N;rw [pow_succ];omega
  have np : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) start)
  have q := (c _ _ _ _ e le (fun _ => rfl) (Nat.zero_le _) start stop).1
  rw [grid_hit e le stop,← x] at q
  exact ⟨N,le_trans (show K ≤ 2^h from s) start,by linarith only [le_of_mul_le_mul_left q np]⟩

lemma below_peak (low : 2 ≤ B) (cy : cycle B T) (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    limsup (firstN (noOmission r)) atTop ≤ peak B T r + loss B := by
  obtain ⟨up,lo⟩ := bounds (unit r)
  refine (limsup_le_iff' lo.isCoboundedUnder_le up).mpr ?_
  intro y z
  filter_upwards [span (control low cy (sub_pos.mpr z) br lim)] with N c
  linarith only [c.2]

#print axioms minimum
#print axioms above_peak
#print axioms below_peak

end
end FirstCurve
