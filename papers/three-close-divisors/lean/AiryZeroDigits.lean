import AiryDigits

/-! Certified decimal bounds for the exact parameters used in the
spectral theorem. Ai here has value one at zero. -/
noncomputable section
namespace AiryODE.Numeric

def α : ℝ := 72901113294722698141863626470393 / 10^32
def β : ℝ := 72901113294722698141863626470394 / 10^32

theorem slope_bounds : α < slope0 ∧ slope0 < β := by
  have u := growA.enclose
  have v := growB.enclose
  norm_num at u v
  have p : (0:ℝ) < 24 := by norm_num
  have l : A.f 24 - slope0 * B.f 24 ≤ 1 := Ai_le p.le
  have r : 0 < A.f 24 - slope0 * B.f 24 := Ai_pos p.le
  have b := B_pos p
  refine And.imp (mul_lt_mul_iff_left₀ b).mp (mul_lt_mul_iff_left₀ b).mp ?_
  change sol 0 24 - slope0 * sol 1 24 ≤ 1 at l
  change 0 < sol 0 24 - slope0 * sol 1 24 at r
  change α * sol 1 24 < slope0 * sol 1 24 ∧ slope0 * sol 1 24 < β * sol 1 24
  unfold α β
  constructor <;> linarith only [u.1,u.2,v.1,v.2,l,r]

def a : ℝ := 2338107410459767038489197252446 / 10^30
def b : ℝ := 2338107410459767038489197252447 / 10^30

theorem sign_left : 0 < Ai.f (-a) := by
  have u := loA.enclose
  have v := loB.enclose
  norm_num at u v
  change 0 < sol 0 (-a) - slope0 * sol 1 (-a)
  have e : sol 1 (-a) < 0 := by norm_num [a];linarith only [v.2]
  have p := mul_lt_mul_of_neg_right slope_bounds.1 e
  norm_num [α,a] at p ⊢
  linarith only [u.1,v.2,p]

theorem sign_right : Ai.f (-b) < 0 := by
  have u := hiA.enclose
  have v := hiB.enclose
  norm_num at u v
  change sol 0 (-b) - slope0 * sol 1 (-b) < 0
  have e : sol 1 (-b) < 0 := by norm_num [b];linarith only [v.2]
  have p := mul_lt_mul_of_neg_right slope_bounds.2 e
  norm_num [β,b] at p ⊢
  linarith only [u.2,v.1,p]

theorem largest :
    2338107410459767038489197252446 / 10^30 < -z ∧
    -z < 2338107410459767038489197252447 / 10^30 :=
  bracket (by norm_num [a]) sign_left sign_right

#print axioms slope_bounds
#print axioms sign_left
#print axioms sign_right
#print axioms largest
end AiryODE.Numeric
