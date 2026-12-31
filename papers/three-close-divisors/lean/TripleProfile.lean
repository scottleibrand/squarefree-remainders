import Root
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace TripleEntropy
open Real MeasureTheory Set intervalIntegral
noncomputable section

def bend (s : ℝ) := log (s/(s-1))
def bendD (s : ℝ) := 1/s - 1/(s-1)
def loss (v u : ℝ) := v*u-1-log (v*u)
def join (v : ℝ) := 1/(1-exp (-(1/v)))
def profile (v : ℝ) := 3/2*loss v (log 3) + ∫ s in (3:ℝ)/2..join v, loss v (bend s)

lemma bend_deriv {s : ℝ} (h : 1 < s) : HasDerivAt bend (bendD s) s := by
  have sp : 0 < s := by linarith
  have sm : 0 < s-1 := by linarith
  have w := ((hasDerivAt_id' s).div ((hasDerivAt_id' s).sub_const 1) sm.ne').log
    (div_pos sp sm).ne'
  convert w using 1 <;> try rfl
  unfold bendD
  simp only [Pi.div_apply]
  field_simp

lemma bot : bend (3/2) = log 3 := by unfold bend; norm_num

lemma top {v : ℝ} (hv : 0 < v) : bend (join v) = 1/v := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 1/v))
  have t : 0 < 1-exp (-(1/v)) := by linarith
  have z : join v / (join v-1) = exp (1/v) := by
    unfold join
    rw [div_eq_iff (by rw [ne_eq,sub_eq_zero,div_eq_iff t.ne'];linarith [exp_pos (-(1/v))])]
    rw [exp_neg]
    rw [exp_neg] at t
    have big := one_lt_exp_iff.mpr (by positivity : 0 < 1/v)
    have nn : exp (1/v)-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [bend,z,log_exp]

theorem profile_eq {v : ℝ} (hv : 0 < v) (ev : equation v=0) : profile v = area v := by
  obtain ⟨l,u⟩ := join_range hv ev
  change 3/2 < join v at l
  have s1 (x) (hx : x ∈ uIcc (3/2) (join v)) : 1 < x := by
    rw [uIcc_of_le l.le] at hx
    linarith [hx.1]
  have mono {x y : ℝ} (hx : 1 < x) (xy : x ≤ y) : bend y ≤ bend x := by
    unfold bend
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith : 0 < y-1) (by linarith : 0 < x-1)]
    nlinarith
  have limits (x) (hx : x ∈ uIcc (3/2) (join v)) : 1/v ≤ bend x ∧ bend x ≤ log 3 := by
    have a := s1 x hx
    rw [uIcc_of_le l.le] at hx
    exact ⟨(top hv).symm.le.trans (mono a hx.2),(mono (by norm_num) hx.1).trans bot.le⟩
  have ve : 1 ≤ 1/v := by rw [le_div_iff₀ hv];linarith [(bracket hv ev).2]
  have vg : 1/v ≤ log 3 := (top hv).symm.le.trans ((mono (by norm_num) l.le).trans bot.le)
  have subset : MapsTo bend (uIcc (3/2) (join v)) (Icc 1 (log 3)) :=
    fun x hx => ⟨ve.trans (limits x hx).1,(limits x hx).2⟩
  have hd : ∀ x ∈ uIcc (3/2) (join v), HasDerivAt bend (bendD x) x :=
    fun x hx => bend_deriv (s1 x hx)
  have cf : ContinuousOn bend (uIcc (3/2) (join v)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have cd : ContinuousOn bendD (uIcc (3/2) (join v)) := by
    unfold bendD
    exact (continuousOn_const.div continuousOn_id (fun x hx => by
      change x ≠ 0;linarith [s1 x hx])).sub
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun x hx => by change x-1 ≠ 0;linarith [s1 x hx]))
  have cc := (kc v).comp cf subset
  have sub := integral_comp_mul_deriv' hd cd ((kc v).mono subset.image_subset)
  rw [bot,top hv] at sub
  have cl : ContinuousOn (fun s => loss v (bend s)) (uIcc (3/2) (join v)) := by
    unfold loss
    have w := (continuousOn_const (c:=v)).mul cf
    exact (w.sub continuousOn_const).sub (w.log fun x hx =>
      (mul_pos hv (lt_of_lt_of_le zero_lt_one (subset hx).1)).ne')
  have main : (∫ s in (3:ℝ)/2..join v, loss v (bend s) + (kernel v ∘ bend) s * bendD s)
      = join v*loss v (bend (join v)) - 3/2*loss v (bend (3/2)) := by
    apply integral_eq_sub_of_hasDerivAt (f:=fun s => s*loss v (bend s)) _ (cl.add (cc.mul cd)).intervalIntegrable
    intro x hx
    have xp : 0 < x := by linarith [s1 x hx]
    have xm : 0 < x-1 := by linarith [s1 x hx]
    have bp : 0 < bend x := lt_of_lt_of_le zero_lt_one (subset hx).1
    have w := (hd x hx).const_mul v
    have z := (hasDerivAt_id' x).mul ((w.sub_const 1).sub (w.log (mul_pos hv bp).ne'))
    have ee : exp (-bend x) = (x-1)/x := by
      rw [exp_neg,bend,exp_log (div_pos xp xm),inv_div]
    have nn : 0 ≤ v-1/bend x := by
      rw [sub_nonneg,div_le_iff₀ bp,mul_comm]
      exact (div_le_iff₀ hv).mp (limits x hx).1
    have k : kernel v (bend x) = (v-1/bend x)*x := by
      rw [kernel,max_eq_right nn,ee,show 1-(x-1)/x=1/x by field_simp;ring]
      field_simp
    convert z using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Function.comp_apply,k,loss]
    field_simp
  have ci : ContinuousOn (fun s => (kernel v ∘ bend) s * bendD s) (uIcc (3/2) (join v)) := cc.mul cd
  have zeroLoss : loss v (1/v) = 0 := by rw [loss,mul_one_div_cancel hv.ne',log_one];ring
  rw [integral_add cl.intervalIntegrable ci.intervalIntegrable,sub,bot,top hv,zeroLoss] at main
  have zero : (∫ x in (1:ℝ)..1/v, kernel v x) = 0 := by
    have eq : (∫ x in (1:ℝ)..1/v, kernel v x) = ∫ _x in (1:ℝ)..1/v, (0:ℝ) := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le ve] at hx
      have nn : v ≤ 1/x := by
        rw [le_div_iff₀ (by linarith [hx.1] : 0 < x),mul_comm]
        exact (le_div_iff₀ hv).mp hx.2
      rw [kernel,max_eq_left (sub_nonpos.mpr nn),zero_div]
    rw [eq];simp
  have q := integral_add_adjacent_intervals
    ((ki v).mono_set (by rw [uIcc_of_le ve,uIcc_of_le gp.le];exact Icc_subset_Icc_right vg))
    ((ki v).mono_set (by rw [uIcc_of_le vg,uIcc_of_le gp.le];exact Icc_subset_Icc_left ve))
  rw [zero,zero_add,integral_symm] at q
  unfold area profile
  linarith
end
end TripleEntropy
#print axioms TripleEntropy.profile_eq

namespace TripleEntropy
open Real Set

theorem costRoot : ∃ v ∈ Ioo (1/log 3) 1, equation v = 0 ∧
    0 < 1-v+log v/log 3 ∧ ∀ B k : ℝ, log 3 * B - 1 = log (3/2)*k →
    1-v+B*log v+k*profile v = 1-v+log v/log 3 := by
  obtain ⟨v,⟨hv,ev⟩,_⟩ := unique_root
  have g := gp0
  have p := lt_trans (by positivity : 0 < 1/log 3) hv.1
  refine ⟨v,hv,ev,?_,?_⟩
  · have a := log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [log_inv] at a
    have l : v⁻¹ < log 3 := by rw [← one_div,div_lt_iff₀ p,mul_comm]; exact (div_lt_iff₀ g).mp hv.1
    have b := mul_lt_mul_of_pos_left l (sub_pos.mpr hv.2)
    rw [sub_mul,one_mul,mul_inv_cancel₀ p.ne'] at b
    rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ g]
    linarith
  · intro B k bal
    apply exponent bal
    rw [profile_eq p ev]
    unfold equation at ev
    rw [neg_mul,neg_div]; linarith
end TripleEntropy
#print axioms TripleEntropy.costRoot
