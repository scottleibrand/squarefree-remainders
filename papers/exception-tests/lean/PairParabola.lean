import PairSlope

/-! Both coordinates give useful bins. These estimates keep track of
the slope even close to the left edge of the scaled parabola. -/
namespace PairBound
noncomputable section

structure Band (R E x y : ℝ) : Prop where
  nn : 0 ≤ x
  lo : 1 ≤ R*x
  hi : x ≤ R
  err : |y-x^2| ≤ E

variable {R E x y z w a u σ : ℝ}

lemma diff_sq (p : Band R E x y) (q : Band R E z w) :
    |(y-w) - (x-z)*(x+z)| ≤ 2*E := by
  rw [show y-w-(x-z)*(x+z) = (y-x^2)-(w-z^2) by ring,two_mul]
  exact (abs_sub ..).trans (add_le_add p.err q.err)

lemma inverse_gap (p : Band R E x y) (q : Band R E z w) :
    |x-z| ≤ R*(2*E + |y-w|) := by
  have rn := p.nn.trans p.hi
  have d := diff_sq p q
  have e : |(x-z)*(x+z)| ≤ 2*E + |y-w| := by
    rw [show (x-z)*(x+z) = (y-w)-((y-w)-(x-z)*(x+z)) by ring,add_comm (2*E)]
    exact (abs_sub ..).trans (add_le_add le_rfl d)
  rw [abs_mul,abs_of_nonneg (add_nonneg p.nn q.nn)] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left e rn)
  have one : 1 ≤ R*(x+z) := by nlinarith [p.lo,mul_nonneg rn q.nn]
  linarith [mul_le_mul_of_nonneg_left one (abs_nonneg (x-z))]

lemma same_box (large : 4 ≤ R) (eps : E ≤ σ) (p : Band R E x y) (q : Band R E z w)
    (bin : |x-z| ≤ σ ∨ |y-w| ≤ σ) : |x-z| ≤ R^2*σ := by
  have sn := (abs_nonneg _).trans (p.err.trans eps)
  have mul : 3*R ≤ R^2 := by nlinarith
  rcases bin with h|h
  · exact h.trans (le_mul_of_one_le_left sn (by nlinarith))
  apply (inverse_gap p q).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right mul sn)
  linarith [mul_le_mul_of_nonneg_left (show 2*E+|y-w| ≤ 3*σ by linarith)
    (show 0 ≤ R by linarith)]

lemma near_band (large : 4 ≤ R) (eps : E ≤ σ) (curv : (R^2*σ)^2 ≤ E)
    (p : Band R E x y) (q : Band R E z w) (r : Band R E a u)
    (pq : |x-z| ≤ R^2*σ) (pr : |x-a| ≤ R^2*σ) (qr : |z-a| ≤ R^2*σ) :
    Near (R^2*(R^2*σ)) (4*E) (2*a) (x-z) (y-w) := by
  let D := R^2*σ
  have dn : 0 ≤ D := (abs_nonneg _).trans pq
  have ad : E ≤ D := eps.trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans (p.err.trans eps)) (by nlinarith))
  have d := diff_sq p q
  have final : 2*E+D*(2*R) ≤ R^2*D := by
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : 2+2*R ≤ R^2) dn]
  refine ⟨pq.trans (le_mul_of_one_le_left dn (by nlinarith)),?_,?_,?_⟩
  · rw [show y-w = (y-w-(x-z)*(x+z)) + (x-z)*(x+z) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (add_nonneg p.nn q.nn)]
    exact (add_le_add d (mul_le_mul pq (by linarith [p.hi,q.hi] : x+z ≤ 2*R)
      (add_nonneg p.nn q.nn) dn)).trans final
  · rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r.nn),mul_comm]
    exact (mul_le_mul pq (by linarith [r.hi] : 2*a ≤ 2*R)
      (mul_nonneg (by norm_num) r.nn) dn).trans
      (le_trans (le_add_of_nonneg_left (by linarith [(abs_nonneg _).trans p.err])) final)
  rw [show y-w-2*a*(x-z) = (y-w-(x-z)*(x+z))+(x-z)*((x-a)+(z-a)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add d (mul_le_mul pq ((abs_add_le ..).trans (add_le_add pr qr))
    (abs_nonneg _) dn)).trans
  linarith

end
end PairBound
