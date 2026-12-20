import FormThue

/-! Remove common content and recover projective distinctness for
primitive vectors of positive second coordinate. -/
namespace Binary

def content (z : Vec) := z.1.gcd z.2
def divideBy (d : ℕ) (z : Vec) : Vec := (z.1/d,z.2/d)
def mulBy (c : ℤ) (z : Vec) : Vec := (c*z.1,c*z.2)

variable {x y : Vec} {F : Fn} {K : ℤ} {d n : ℕ}

lemma Hom.eval_mul (hf : Hom n F) (c : ℤ) (z : Vec) :
    F (mulBy c z) = c^n*F z := by
  induction n generalizing F with
  | zero => rw [pow_zero,one_mul]; exact const_eq hf _ _
  | succ n ih =>
    obtain ⟨u,v,a,b,e⟩ := hf
    rw [e (mulBy c z),e z,ih a,ih b]
    simp only [mulBy]
    ring

lemma inflate (h : content x = d) : mulBy d (divideBy d x) = x := by
  subst d
  exact Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..))

lemma content_pos (xp : 0 < x.2) : 0 < content x := by
  exact Nat.pos_of_ne_zero (fun e => xp.ne' (Int.gcd_eq_zero_iff.mp e).2)

lemma reduced (h : content x = d) (xp : 0 < x.2) :
    IsCoprime (divideBy d x).1 (divideBy d x).2 ∧ 0 < (divideBy d x).2 := by
  have dp : 0 < d := h ▸ content_pos xp
  constructor
  · subst d
    simp only [Int.isCoprime_iff_nat_coprime,divideBy,content,
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left ..),
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right ..),Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd (content_pos xp)
  exact Int.pos_of_mul_pos_right (by
    change 0 < (mulBy d (divideBy d x)).2
    rwa [inflate h]) (by positivity : 0 < (d:ℤ))

lemma cross_dvd (xp : IsCoprime x.1 x.2) (h : wedge x y = 0) : x.2 ∣ y.2 := by
  apply xp.symm.dvd_of_dvd_mul_left
  rw [← sub_eq_zero.mp h]
  exact dvd_mul_right ..

lemma cross_same (xp : IsCoprime x.1 x.2) (yp : IsCoprime y.1 y.2)
    (vx : 0 < x.2) (vy : 0 < y.2) (h : wedge x y = 0) : x = y := by
  have l := Int.le_of_dvd vy (cross_dvd xp h)
  have r := Int.le_of_dvd vx (cross_dvd yp (by unfold wedge at h ⊢;linear_combination -h))
  have b := l.antisymm r
  apply Prod.ext _ b
  apply mul_left_cancel₀ vx.ne'
  have e := sub_eq_zero.mp h
  rwa [← b,mul_comm x.1,eq_comm] at e

lemma content_level (hf : Hom n F) (h : content x = d) (level : F x = K) :
    (d:ℤ)^n*F (divideBy d x) = K := by
  rw [← hf.eval_mul,inflate h,level]

lemma pure_lift (hp : Pure n F K) (d : ℕ) (dp : 0 < d) : Pure n F ((d:ℤ)^n*K) := by
  obtain ⟨v,t,vn,tn,e⟩ := hp
  refine ⟨v,d*t,vn,mul_ne_zero (by positivity) tn,fun z => ?_⟩
  rw [mul_pow,mul_assoc,e,mul_assoc]

lemma reduce_wedge (a : content x = d) (b : content y = d) :
    (d:ℤ)^2 * wedge (divideBy d x) (divideBy d y) = wedge x y := by
  calc
    _ = wedge (mulBy d (divideBy d x)) (mulBy d (divideBy d y)) := by
      simp only [wedge,mulBy];ring
    _ = _ := by rw [inflate a,inflate b]

end Binary
