import PairScale

/-! Translate the integer witness equation into the scaled band estimate.
The sign of the shift difference is immaterial. -/
namespace PairBound
noncomputable section

structure Box (R X Q V : ℕ) (p : Point) : Prop where
  up : 0 < p.u
  vp : 0 < p.v
  rp : 0 < p.r
  sp : 0 < p.s
  uq : p.u ≤ Q
  vq : p.v ≤ Q
  rv : p.r ≤ V
  sv : p.s ≤ V
  left : p.v ≤ (R:ℤ)*p.u
  right : p.u ≤ (R:ℤ)*p.v
  high : (X:ℤ) ≤ (R:ℤ)^2*(p.u^2*p.s)
  diff : |eqn false p| ≤ R

variable {R X Q V Y : ℕ} {p q : Point}

lemma Box.base (b : Box R X Q V p) : p.base := ⟨b.vp,b.sp⟩

lemma Box.den (b : Box R X Q V p) : p.denom ≤ (Q:ℝ)*V := by
  unfold Point.denom
  exact mul_le_mul (by exact_mod_cast b.vq) (by exact_mod_cast b.sv)
    (by exact_mod_cast b.sp.le) (by positivity)

lemma Box.lo (b : Box R X Q V p) : (X:ℝ) ≤ (R:ℝ)^4*((p.v:ℝ)^2*p.s) := by
  have k : (X:ℤ) ≤ (R:ℤ)^4*(p.v^2*p.s) := by
    apply b.high.trans
    have le := pow_le_pow_left₀ b.up.le b.right 2
    have t := mul_le_mul_of_nonneg_right le b.sp.le
    apply (mul_le_mul_of_nonneg_left t (sq_nonneg (R:ℤ))).trans
    exact le_of_eq (by ring)
  exact_mod_cast k

lemma Box.toBand (b : Box R X Q V p) (xp : 0 < X) :
    Band R (err R X) p.U p.V := by
  have vp : 0 < (p.v:ℝ) := by exact_mod_cast b.vp
  have sp : 0 < (p.s:ℝ) := by exact_mod_cast b.sp
  have up : 0 < (p.u:ℝ) := by exact_mod_cast b.up
  unfold Point.U Point.V
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ vp,one_mul]
    exact_mod_cast b.left
  · rw [div_le_iff₀ vp]
    exact_mod_cast b.right
  have id : (p.r:ℝ)/p.s-((p.u:ℝ)/p.v)^2 =
      -(eqn false p:ℝ)/((p.v:ℝ)^2*p.s) := by
    simp only [eqn,Bool.false_eq_true,ite_false]
    push_cast
    field_simp
    ring
  have k : |(eqn false p:ℝ)| ≤ R := by exact_mod_cast b.diff
  rw [id,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < (p.v:ℝ)^2*p.s),err,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul k b.lo (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma Box.rangeU (b : Box R X Q V p) (s : Scale R X Q V Y) :
    0 ≤ p.U ∧ p.U ≤ ↑(2*R^2:ℕ) := by
  have t := b.toBand s.xp
  refine ⟨t.nn,t.hi.trans ?_⟩
  push_cast
  nlinarith [s.real]

lemma Box.rangeV (b : Box R X Q V p) (s : Scale R X Q V Y) :
    0 ≤ p.V ∧ p.V ≤ ↑(2*R^2:ℕ) := by
  have t := b.toBand s.xp
  have rp := b.rp
  have sp := b.sp
  refine ⟨by unfold Point.V;positivity,?_⟩
  have yp := s.yp
  have yi : (1:ℝ) ≤ Y := by exact_mod_cast yp
  have e : step Y ≤ 1 := by
    rw [step,div_le_iff₀ (by positivity)]
    nlinarith
  have k := (abs_le.mp (t.err.trans (s.close'.trans e))).2
  push_cast
  nlinarith [s.real,pow_le_pow_left₀ t.nn t.hi 2]

lemma Box.rigid (u : Box R X Q V p) (v : Box R X Q V q)
    (s : Scale R X Q V Y) (same : p.V = q.V) :
    p.u*q.v = q.u*p.v := by
  have d := inverse_gap (u.toBand s.xp) (v.toBand s.xp)
  rw [same,sub_self,abs_zero,add_zero] at d
  have den : (p.v:ℝ)*q.v ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast u.vq) (by exact_mod_cast v.vq)
      (by exact_mod_cast v.vp.le) (by positivity)
  have pos : (0:ℝ) < (p.v:ℝ)*q.v := mul_pos
    (by exact_mod_cast u.vp) (by exact_mod_cast v.vp)
  apply sub_eq_zero.mp
  change du p q = 0
  apply cast_small
  rw [du_eq u.base v.base,mul_assoc,abs_mul,abs_of_pos pos]
  exact (mul_le_mul d den pos.le ((abs_nonneg _).trans d)).trans_lt s.sep'

end
end PairBound
