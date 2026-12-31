import ArcBand
import ArcData
/-! The logarithm on a full continuum of points, obtained from the
initial value and a derivative residual. -/
noncomputable section
open Real Set
namespace AiryODE.Arc
open Poly Data

def point (t : ℝ) := 3/2+width*t
def span := Icc (3/2:ℝ) 2
def smooth (t : ℝ) := approx F q t

variable {x t : ℝ}
theorem qp : 0 < q := by decide +kernel
theorem ep : 0 < E := by decide +kernel

theorem span_pos (h : x ∈ span) : 0 < x ∧ 0 < x-1 :=
  ⟨by linarith [h.1],by linarith [h.1]⟩

theorem point_span (h : t ∈ Icc (0:ℝ) 1) : point t ∈ span := by
  have u := mul_nonneg width_pos.le h.1
  have w := mul_le_of_le_one_right width_pos.le h.2
  unfold point
  exact ⟨by linarith,by linarith [width_small]⟩

theorem dx (h : x ∈ span) :
    HasDerivAt shape (-(1/(x*(x-1)))) x := by
  obtain ⟨p,e⟩ := span_pos h
  have u := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const 1) e.ne').log
    (div_pos p e).ne'
  convert u using 1 <;> try rfl
  simp only [Pi.div_apply]
  field_simp
  ring

theorem range_shape (h : x ∈ span) : 1/2 ≤ shape x ∧ shape x ≤ 2 := by
  obtain ⟨p,e⟩ := span_pos h
  have l : 2 ≤ x/(x-1) := (le_div_iff₀ e).mpr (by linarith [h.2])
  have r : x/(x-1) ≤ 3 := (div_le_iff₀ e).mpr (by linarith [h.1])
  have n := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  unfold shape
  exact ⟨le_trans (by linarith only [n]) (log_le_log (by norm_num) l),
    (log_le_log (div_pos p e) r).trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])⟩

theorem X_eq (t : ℝ) : approx X q t = point t := by
  norm_num [approx,eval,X,q,Data.W,point,width,num,scale];ring

theorem Y_eq (t : ℝ) : approx Y q t = point t - 1 := by
  norm_num [approx,eval,Y,q,Data.W,point,width,num,scale];ring

theorem width_eq : (Data.W:ℝ)/q = width := by norm_num [Data.W,q,width,num,scale]
theorem eps_eq : 1/(E:ℝ) = eps := by norm_num [E,eps]
theorem unit (h : t ∈ Icc (0:ℝ) 1) : |t| ≤ 1 := by rw [abs_of_nonneg h.1];exact h.2

theorem smooth_residual (h : t ∈ Icc (0:ℝ) 1) :
    |approx (jet F) q t - -(width/(point t*(point t-1)))| ≤ 2*eps := by
  have p := log_residual (unit h) qp ep logCheck
  rw [X_eq,Y_eq,width_eq,eps_eq] at p
  have b : 1/2 ≤ point t * (point t-1) := by nlinarith [(point_span h).1]
  have e : 0 < point t*(point t-1) := by linarith
  rw [← mul_le_mul_iff_right₀ e,← abs_of_pos e,← abs_mul]
  rw [abs_of_pos e,mul_sub,mul_neg,mul_div_cancel₀ width e.ne',sub_neg_eq_add]
  exact p.trans (by linarith only [mul_le_mul_of_nonneg_right b eps_pos.le])

theorem smooth_start : |smooth 0 - shape (point 0)| ≤ eps := by
  have a := log3
  rw [Band] at a
  rw [smooth,F,approx_zero]
  norm_num [q,shape,point,num,scale,eps] at a ⊢
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2]

theorem dpoint (r : ℝ) : HasDerivAt point width r := by
  have h := (((hasDerivAt_id' r).const_mul width).const_add ((3:ℝ)/2))
  rw [mul_one] at h
  exact h

theorem smooth_error (h : t ∈ Icc (0:ℝ) 1) :
    |smooth t - shape (point t)| ≤ 3*eps := by
  rcases h.1.eq_or_lt with a|p
  · rw [← a]
    exact smooth_start.trans (by linarith [eps_pos])
  have d (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivAt (fun y => smooth y - shape (point y))
        (approx (jet F) q r - -(width/(point r*(point r-1)))) r := by
    have e := (dx (point_span (show r ∈ Icc 0 1 from ⟨hr.1,hr.2.trans h.2⟩))).comp r
      (dpoint r)
    convert (deriv F r q).sub e using 1 <;> try rfl
    ring
  obtain ⟨r,hr,w⟩ := chord p d
  have v := smooth_residual (show r ∈ Icc 0 1 from ⟨hr.1.le,hr.2.le.trans h.2⟩)
  rw [sub_zero] at w
  rw [← sub_add_cancel (smooth t-shape (point t)) (smooth 0-shape (point 0)),w]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [smooth_start,mul_le_mul v (unit h) (abs_nonneg _)
    (show 0 ≤ 2*eps by have := eps_pos;positivity)]

#print axioms dx
#print axioms range_shape
#print axioms smooth_residual
#print axioms smooth_error
end AiryODE.Arc
