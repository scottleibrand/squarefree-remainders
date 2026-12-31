import AirySeries
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Select the recessive real solution without quoting Airy asymptotics. -/
noncomputable section
open Real Set
namespace AiryODE

structure Solution where
  f : ℝ → ℝ
  g : ℝ → ℝ
  df : ∀ x, HasDerivAt f (g x) x
  dg : ∀ x, HasDerivAt g (x*f x) x

namespace Solution
theorem cf (u : Solution) : Continuous u.f := continuous_iff_continuousAt.mpr
  fun x => (u.df x).continuousAt
theorem cg (u : Solution) : Continuous u.g := continuous_iff_continuousAt.mpr
  fun x => (u.dg x).continuousAt

theorem det (u v : Solution) (x : ℝ) :
    u.f x * v.g x - u.g x * v.f x = u.f 0 * v.g 0 - u.g 0 * v.f 0 := by
  let W := fun y => u.f y*v.g y - u.g y*v.f y
  have d (t : ℝ) : HasDerivAt W 0 t := by
    have h := ((u.df t).mul (v.dg t)).sub ((u.dg t).mul (v.df t))
    convert h using 1
    · ring
  exact is_const_of_deriv_eq_zero (f := W) (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x 0

def subMul (u v : Solution) (c : ℝ) : Solution where
  f x := u.f x - c*v.f x
  g x := u.g x - c*v.g x
  df x := (u.df x).sub ((v.df x).const_mul _)
  dg x := by
    convert (u.dg x).sub ((v.dg x).const_mul c) using 1
    · ring
end Solution

def A : Solution := ⟨sol 0,vel 0,dsol 0 (by decide),dvel 0⟩
def B : Solution := ⟨sol 1,vel 1,dsol 1 (by decide),dvel 1⟩
@[simp] theorem A0 : A.f 0 = 1 := by simp [A,sol_zero]
@[simp] theorem A0' : A.g 0 = 0 := by simp [A,vel_zero]
@[simp] theorem B0 : B.f 0 = 0 := by simp [B,sol_zero]
@[simp] theorem B0' : B.g 0 = 1 := by simp [B,vel_zero]

theorem A_lower {x : ℝ} (h : 0 ≤ x) : 1 ≤ A.f x := by
  simpa [A] using sol_lower 0 h
theorem B_lower {x : ℝ} (h : 0 ≤ x) : x ≤ B.f x := by
  simpa [B] using sol_lower 1 h
theorem B_pos {x : ℝ} (h : 0 < x) : 0 < B.f x := h.trans_le (B_lower h.le)
theorem B'_lower {x : ℝ} (h : 0 ≤ x) : 1 ≤ B.g x := by
  simpa [B] using vel_lower 1 h
theorem B'_pos {x : ℝ} (h : 0 ≤ x) : 0 < B.g x := one_pos.trans_le (B'_lower h)

theorem W (x : ℝ) : A.f x * B.g x - A.g x * B.f x = 1 := by
  simpa using A.det B x

theorem leftRatio : StrictAntiOn (fun x => A.f x/B.f x) (Ioi 0) := by
  have d (x : ℝ) (h : x ∈ Ioi (0:ℝ)) := (A.df x).div (B.df x) (B_pos h).ne'
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi _) (f' :=
    fun x => (A.g x*B.f x-A.f x*B.g x)/(B.f x)^2)
    (fun x h => (d x h).continuousAt.continuousWithinAt)
    (fun x h => (d x (interior_subset h)).hasDerivWithinAt) ?_
  intro x hx
  exact div_neg_of_neg_of_pos (by linarith [W x])
    (sq_pos_of_pos (B_pos (interior_subset hx)))

theorem rightRatio : MonotoneOn (fun x => A.g x/B.g x) (Ici 0) := by
  have d (x : ℝ) (h : x ∈ Ici (0:ℝ)) := (A.dg x).div (B.dg x) (B'_pos h).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' :=
    fun x => (x*A.f x*B.g x-A.g x*(x*B.f x))/(B.g x)^2)
    (fun x h => (d x h).continuousAt.continuousWithinAt)
    (fun x h => (d x (interior_subset h)).hasDerivWithinAt) ?_
  intro x hx
  have h : 0 ≤ x := interior_subset hx
  exact div_nonneg (by linarith only [congrArg (fun y => x*y) (W x),h]) (sq_nonneg _)

def ratios : Set ℝ := (fun x => A.f x / B.f x) '' Ioi 0
def slope0 : ℝ := sInf ratios

theorem ratios_ne : ratios.Nonempty := ⟨_,1,(show (0:ℝ) < 1 by norm_num),rfl⟩
theorem ratios_bdd : BddBelow ratios := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact div_nonneg (zero_le_one.trans (A_lower (le_of_lt hx))) (B_pos hx).le

theorem slope0_lt {x : ℝ} (hx : 0 < x) : slope0 < A.f x / B.f x := by
  have h : 0 < x+1 := by linarith
  exact (csInf_le ratios_bdd (show A.f (x+1)/B.f (x+1) ∈ ratios from
    ⟨_,h,rfl⟩)).trans_lt (leftRatio hx h (by linarith))

theorem le_slope0 {x : ℝ} (hx : 0 ≤ x) : A.g x / B.g x ≤ slope0 := by
  have aux (y : ℝ) (hy : 0 < y) : A.g y / B.g y < A.f y / B.f y := by
    rw [div_lt_div_iff₀ (B'_pos hy.le) (B_pos hy)]
    linarith [W y]
  apply le_csInf ratios_ne
  rintro _ ⟨y,hy,rfl⟩
  change 0 < y at hy
  rcases le_or_gt x y with h | h
  · exact (rightRatio hx (le_of_lt hy) h).trans (aux y hy).le
  · exact (aux x (lt_trans hy h)).le.trans (leftRatio hy (lt_trans hy h) h).le

/-- The solution normalized to Ai(0)=1 here. -/
def Ai : Solution := A.subMul B slope0
@[simp] theorem Ai0 : Ai.f 0 = 1 := by simp [Ai,Solution.subMul]

theorem Ai_pos {x : ℝ} (h : 0 ≤ x) : 0 < Ai.f x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  exact sub_pos.mpr ((lt_div_iff₀ (B_pos h)).mp (slope0_lt h))

theorem Ai_noninc {x : ℝ} (h : 0 ≤ x) : Ai.g x ≤ 0 := by
  exact sub_nonpos.mpr ((div_le_iff₀ (B'_pos h)).mp (le_slope0 h))

theorem Ai_det (x : ℝ) : Ai.f x * B.g x - Ai.g x * B.f x = 1 := by
  simpa using Ai.det B x

#print axioms W
#print axioms Ai_pos
#print axioms Ai_noninc
