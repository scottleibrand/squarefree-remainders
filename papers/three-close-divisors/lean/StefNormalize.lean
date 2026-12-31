import StefTest
namespace StefPrime.Compare
open Real MeasureTheory StefGeom StefOrder Filter Topology
noncomputable section

def refval (F : Test) (s y : ℝ) := F s (y + log 3)
def mark (F : Test) (s y : ℝ) (Z : Set ℝ) (x : ℝ) :=
  F s (y + log (ratio Z x)) / refval F s y
def base (F : Test) (s y : ℝ) := F s y / refval F s y
def move (F : Test) (s y d h : ℝ) :=
  (exp (-b0*h) * F (s-h) (y-h+d)) / refval F s y
def normal (F : Test) (L t : ℝ) (Z : Set ℝ) :=
  amp L t Z * refval F (log L-t) (state Z t)

variable {F : Test} {L t w : ℝ} {Z : Set ℝ} {s y : ℝ}

lemma refpos (sf : Soft F) (s y : ℝ) : 0 < refval F s y := sf.pos _ _

lemma mark_meas (sf : Soft F) (hz : IsCompact Z) (s y : ℝ) :
    Measurable (mark F s y Z) :=
  (sf.cont.measurable.comp (measurable_const.prodMk
    (measurable_const.add (measRatio hz.measurableSet).log))).div_const _

lemma mark_pos (sf : Soft F) (s y : ℝ) (Z : Set ℝ) (x : ℝ) : 0 ≤ mark F s y Z x :=
  (div_pos (sf.pos _ _) (refpos sf _ _)).le

lemma mark_upper (sf : Soft F) (hz : IsCompact Z) (hw : 0 < length Z) (s y : ℝ) (x : ℝ) :
    mark F s y Z x ≤ exp (2/1000*(log 3 - log (ratio Z x))) := by
  rw [mark,div_le_iff₀ (refpos sf _ _)]
  have l := ratioRange hz hw x
  have b := log_le_log (zero_lt_one.trans_le l.1) l.2
  have u := sf.shift s (y + log (ratio Z x)) (y + log 3)
  rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr b)] at u
  exact u

lemma base_bounds (sf : Soft F) (s y : ℝ) :
    1 ≤ base F s y * Q0 ∧ base F s y ≤ Q0 := by
  have l := log_pos (by norm_num : (1:ℝ) < 3)
  have h := sf.shift s (y+log 3) y
  have k := sf.shift s y (y+log 3)
  rw [show y - (y+log 3) = -log 3 by ring,abs_neg,abs_of_pos l] at h
  rw [add_sub_cancel_left,abs_of_pos l] at k
  rw [base,div_mul_eq_mul_div,le_div_iff₀ (refpos sf _ _),one_mul,mul_comm,
      div_le_iff₀ (refpos sf _ _)]
  exact ⟨h,k⟩

lemma move_limit (sf : Soft F) (s y : ℝ) :
    Tendsto (move F s y (log 3)) (𝓝[>] 0) (𝓝 1) := by
  have p := refpos sf s y
  have q : Continuous (fun h => F (s-h) (y-h+log 3)) :=
    sf.cont.comp (show Continuous (fun h => (s-h,y-h+log 3)) by fun_prop)
  have j : Continuous (move F s y (log 3)) := by
    unfold move
    exact (Continuous.mul (by fun_prop) q).div_const _
  have e : move F s y (log 3) 0 = 1 := by
    simp only [move,sub_zero,mul_zero,exp_zero,one_mul]
    exact div_self p.ne'
  exact e ▸ (j.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

lemma split_move (sf : Soft F) (hs : 0 < s) (hw : 0 < length Z) (t : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      exp (-((if 1 ≤ length Z/exp t then (1:ℝ)/1000 else 0)*h)) *
        move F s (state Z t) 0 h +
      b0*h*exp (-(1/1000*h))*move F s (state Z t) (log 3) h ≤ base F s (state Z t) := by
  have e : 0 ≤ state Z t ↔ 1 ≤ length Z/exp t := by
    rw [state_eq hw,log_nonneg_iff (by positivity)]
  filter_upwards [sf.pieces s hs (state Z t)] with h r
  simp only [e] at r
  simp only [move,base,add_zero,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right r (refpos sf _ _).le

lemma norm_pos (sf : Soft F) (L t : ℝ) (Z : Set ℝ) : 0 < normal F L t Z :=
  mul_pos (amp_pos _ _ _) (refpos sf _ _)

lemma raw_base (sf : Soft F) (L t : ℝ) (Z : Set ℝ) :
    raw F L t Z = normal F L t Z * ((1+2/5*(moment Z/(exp t)^3))*base F (log L-t) (state Z t)) := by
  have p := refpos sf (log L-t) (state Z t)
  unfold raw normal base
  field_simp

lemma raw_move (sf : Soft F) (L t h : ℝ) (Z : Set ℝ) :
    raw F L (t+h) Z = normal F L t Z *
      ((1+2/5*(moment Z/(exp t)^3)*exp (-3*h))*move F (log L-t) (state Z t) 0 h) := by
  have p := refpos sf (log L-t) (state Z t)
  have e : moment Z/(exp (t+h))^3 = moment Z/(exp t)^3 * exp (-3*h) := by
    rw [exp_add,mul_pow,neg_mul,exp_neg,show exp (3*h)=(exp h)^3 by
      simpa using exp_nat_mul h 3]
    ring
  rw [raw,normal,move,e,← sub_sub,add_zero,show state Z (t+h) = state Z t - h by
    unfold state;ring,amp,amp,mul_add (-b0),exp_add]
  field_simp

lemma raw_jump (sf : Soft F) (hz : IsCompact Z) (hw : 0 < length Z)
    (L t x : ℝ) (m : x ∉ Z) :
    raw F L t (addLabel Z x) = normal F L t Z *
      jumped Z (exp t) (mark F (log L-t) (state Z t) Z) x := by
  have p := refpos sf (log L-t) (state Z t)
  have pr := (zero_lt_one.trans_le (ratioRange hz hw x).1)
  have e : length (addLabel Z x) = length Z * ratio Z x := by
    rw [ratio,mul_div_cancel₀ _ hw.ne']
  have g : state (addLabel Z x) t = state Z t + log (ratio Z x) := by
    rw [state,e,log_mul hw.ne' pr.ne',state];ring
  rw [raw,g,normal,amp,amp,e,log_mul hw.ne' pr.ne',mul_add (-a0),exp_add]
  simp only [jumped,jumpFactor,mark,dead,Set.indicator_of_notMem m,sub_zero,one_mul,nextM]
  field_simp

end
end StefPrime.Compare
#print axioms StefPrime.Compare.raw_jump
#print axioms StefPrime.Compare.raw_move
