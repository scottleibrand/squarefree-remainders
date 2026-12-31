import AiryRemainder

/-! Small exact polynomial checker for the Airy integral. Integer
coefficients are in increasing degree. A residual is certified on the
whole unit interval by the sum of its absolute coefficients. -/
namespace AiryODE.Arc
abbrev Poly := List ℤ

namespace Poly
noncomputable def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | h::p, t => h + t * eval p t

def norm : Poly → ℤ
  | [] => 0
  | h::p => |h| + norm p

def add : Poly → Poly → Poly
  | [], q => q
  | h::p, [] => h::p
  | h::p, k::q => (h+k)::add p q

def smul (a : ℤ) : Poly → Poly
  | [] => []
  | h::p => (a*h)::smul a p

def mul : Poly → Poly → Poly
  | [], _ => []
  | h::p, q => add (smul h q) (0::mul p q)

def jet : Poly → Poly
  | [] => []
  | _::p => add p (0::jet p)

def sum : Poly → ℤ
  | [] => 0
  | h::p => h + sum p

variable (p q : Poly) (x : ℝ)

theorem bound (h : |x| ≤ 1) : |eval p x| ≤ (norm p : ℝ) := by
  induction p with
  | nil => simp [eval,norm]
  | cons a p ih =>
    rw [eval,norm,Int.cast_add,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) h).trans ih)

theorem eval_add : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [eval,add]
  | cons a p ih =>
    cases q with
    | nil => simp [eval,add]
    | cons b q =>
      rw [add,eval,eval,eval,ih,Int.cast_add]
      ring

theorem eval_smul (a : ℤ) : eval (smul a p) x = a*eval p x := by
  induction p with
  | nil => simp [eval,smul]
  | cons b p ih =>
    rw [smul,eval,eval,ih,Int.cast_mul]
    ring

theorem eval_mul : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [eval,mul]
  | cons a p ih =>
    rw [mul,eval_add,eval_smul,eval,ih,eval,Int.cast_zero]
    ring

theorem eval_jet : HasDerivAt (eval p) (eval (jet p) x) x := by
  induction p with
  | nil =>
    simpa only [eval,jet] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have u := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [jet,eval_add,eval,Int.cast_zero,zero_add]
    rw [one_mul] at u
    exact u

theorem eval_one : eval p 1 = (sum p : ℝ) := by
  induction p with
  | nil => simp [sum,eval]
  | cons a p ih => simp [sum,eval,ih]

theorem eval_single (a : ℤ) : eval [a] x = a := by simp [eval]

noncomputable def approx (p : Poly) (b : ℤ) (x : ℝ) := eval p x / b

theorem deriv (b : ℤ) : HasDerivAt (approx p b) (approx (jet p) b x) x :=
  (eval_jet p x).div_const _

theorem approx_one (b c : ℤ) (h : sum p = c) : approx p b 1 = (c:ℝ)/b := by
  rw [approx,eval_one,h]

theorem approx_zero (a b : ℤ) : approx (a::p) b 0 = (a:ℝ)/b := by
  simp [approx,eval]

#print axioms bound
#print axioms eval_mul
#print axioms deriv
end Poly
end AiryODE.Arc
