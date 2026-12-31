import BendConclusion
namespace TripleBend
open Real Filter CapHistory Tangent
noncomputable section

/-- Polynomial dependence on a variable restricted to [1,∞). -/
def Degree (n : ℕ) (f : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |f x| ≤ C*x^n

namespace Degree
variable {m n : ℕ} {f g : ℝ → ℝ}

lemma const (b : ℝ) : Degree 0 (fun _ => b) := by
  exact ⟨|b|+1,by positivity,fun x _ => by rw [pow_zero,mul_one];linarith⟩

lemma arg : Degree 1 (fun x => x) := by
  exact ⟨1,zero_lt_one,fun x h => by rw [one_mul,pow_one,abs_of_nonneg (zero_le_one.trans h)]⟩

lemma add (hf : Degree m f) (hg : Degree n g) : Degree (max m n) (fun x => f x + g x) := by
  obtain ⟨A,a,u⟩ := hf
  obtain ⟨B,b,v⟩ := hg
  refine ⟨A+B,by positivity,fun x h => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((u _ h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _)) a.le))
    ((v _ h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right _ _)) b.le)))

lemma mul (hf : Degree m f) (hg : Degree n g) : Degree (m+n) (fun x => f x * g x) := by
  obtain ⟨A,a,u⟩ := hf
  obtain ⟨B,b,v⟩ := hg
  refine ⟨A*B,by positivity,fun x h => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (u _ h) (v _ h) (abs_nonneg _) ((abs_nonneg _).trans (u _ h))

lemma pow (hf : Degree m f) (n : ℕ) : Degree (m*n) (fun x => f x ^ n) := by
  obtain ⟨A,a,u⟩ := hf
  refine ⟨A^n,by positivity,fun x h => ?_⟩
  rw [abs_pow,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (u _ h) n

theorem tangent : Degree 7 lossTwo := by
  have p : Degree 3 lossOne := ((const 1).add ((const 16).mul arg)).add
    ((const 16).mul (((const (exp 1)).mul
      (((const 1).add ((const 32).mul arg)).pow 2)).mul arg))
  exact (const 1).add (((const 3).add
    ((const 2).mul (p.mul ((const 1).add ((const 2).mul arg))))).mul p)

theorem extra (w B : ℝ) : Degree 11 (extras w B) := by
  have p : Degree 1 (radBound w) := (const _).add arg
  have q : Degree 3 (fun x => radiusCost (radBound w x)) :=
    (const 30).mul ((const 1).add ((const (63/50)).mul
      (show Degree 3 (fun x => 2*radBound w x ^ 3/3) by
        simp only [div_eq_mul_inv]; exact ((const 2).mul (p.pow 3)).mul (const _))))
  have e : Degree 3 (fixedFee w B) := ((((q.mul (const _)).mul (const _)).add
    (const _)).add (const 1))
  exact ((e.mul (const _)).mul tangent).mul ((const 8).add arg)

theorem allFees (w B D : ℝ) : Degree 14 (fun x =>
    extras w B x * (512*x) * exp 25 * (D * (8+x)^2)) :=
  (((extra w B).mul ((const 512).mul arg)).mul (const _)).mul
    ((const D).mul (((const 8).add arg).pow 2))

end Degree
end
end TripleBend
#print axioms TripleBend.Degree.allFees
