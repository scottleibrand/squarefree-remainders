import PairMap
import Mathlib.Tactic.FieldSimp

/-! A cubic taking a nonzero constant value at four distinct projective
points on a line must be a scalar multiple of the cube of that line's
homogeneous part. We keep the resulting equations integral. -/
namespace PairBound.Modular
open Finset Polynomial
open scoped Classical
noncomputable section

def project (g : Cubic) : Polynomial ℚ :=
  C (g.a:ℚ)*X^3 + C (g.b:ℚ)*X^2 + C (g.c:ℚ)*X + C (g.d:ℚ)

lemma project_zero {g : Cubic} (h : project g = 0) :
    g.a = 0 ∧ g.b = 0 ∧ g.c = 0 ∧ g.d = 0 := by
  have z (i : ℕ) := congrArg (fun P : Polynomial ℚ => P.coeff i) h
  refine ⟨?_,?_,?_,?_⟩
  · have e := z 3
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 2
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 1
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 0
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e

variable {ι : Type} {p : ι → Point} {S : Finset ι} {g : Cubic}

theorem homogeneous (inj : simple p S) (many : 3 < S.card)
    (vp : ∀ i ∈ S, 0 < (p i).v)
    (z : ∀ i ∈ S, g.eval (p i).u (p i).v = 0) :
    g.a = 0 ∧ g.b = 0 ∧ g.c = 0 ∧ g.d = 0 := by
  apply project_zero
  by_contra ne
  let slope (i : ι) : ℚ := (p i).u / ((p i).v:ℚ)
  have v (i : ι) (hi : i ∈ S) : (0:ℚ) < (p i).v := by exact_mod_cast vp i hi
  have one : Set.InjOn slope ↑S := by
    intro i hi j hj e
    have a := (div_eq_div_iff (v i hi).ne' (v j hj).ne').mp e
    exact inj i hi j hj (by exact_mod_cast a)
  have sub : (S.image slope).val ⊆ (project g).roots := by
    intro w hw
    rw [Finset.mem_val,mem_image] at hw
    obtain ⟨i,hi,rfl⟩ := hw
    apply (mem_roots ne).mpr
    have vi := v i hi
    have eq := z i hi
    unfold Cubic.eval at eq
    change (project g).eval (slope i) = 0
    simp only [project,eval_add,eval_mul,eval_C,eval_pow,eval_X,slope]
    field_simp
    have ec : (g.a:ℚ)*(p i).u^3 + g.b*(p i).u^2*(p i).v +
      g.c*(p i).u*(p i).v^2 + g.d*(p i).v^3 = 0 := by exact_mod_cast eq
    linear_combination ec
  have d : (project g).natDegree ≤ 3 := by unfold project; compute_degree!
  have e := (card_le_degree_of_subset_roots sub).trans d
  rw [card_image_of_injOn one] at e
  exact many.not_ge e

variable {f : Form} {a b t K h : ℤ}

theorem on_line (inj : simple p S) (many : 3 < S.card)
    (vp : ∀ i ∈ S, 0 < (p i).v) (kn : K ≠ 0)
    (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (same : ∀ i ∈ S, b*(p i).u - a*(p i).v = t)
    (mm : ∀ i ∈ S, f.maps (p i))
    (eq : ∀ i ∈ S, eqn false (p i) = h) (i : ι) (hi : i ∈ S) :
    t^3*(p i).s = h*b^2*(3*t-2*b*(p i).u) ∧
    t^3*(p i).r = h*a^2*(a*(p i).v-3*b*(p i).u) := by
  let g : Cubic := ⟨t^3*f.c - K*b^3,t^3*f.d + 3*K*b^2*a,
     -t^3*f.a - 3*K*b*a^2,-t^3*f.b + K*a^3⟩
  have z (j : ι) (hj : j ∈ S) : g.eval (p j).u (p j).v = 0 := by
    have e := level j hj
    simp only [Form.cubic,Bool.false_eq_true,ite_false,Cubic.eval] at e
    simp only [g,Cubic.eval,← same j hj]
    linear_combination ((b*(p j).u - a*(p j).v)^3)*e
  obtain ⟨A,B,C,D⟩ := homogeneous inj many vp z
  simp only [g] at A B C D
  have s := same i hi
  have m := mm i hi
  have l := level i hi
  rw [direct] at l
  have e := eq i hi
  change (p i).u^2*(p i).s - (p i).v^2*(p i).r = h at e
  unfold Form.maps at m
  have y : K*(p i).s = h*f.y (p i).u (p i).v := by
    rw [← e,← l]
    linear_combination (p i).v^2*m
  have x : K*(p i).r = h*f.x (p i).u (p i).v := by
    rw [← e,← l]
    linear_combination (p i).u^2*m
  unfold Form.y at y
  unfold Form.x at x
  constructor <;> apply mul_left_cancel₀ kn
  · linear_combination t^3*y + h*(p i).u*A + h*(p i).v*B + 3*h*K*b^2*s
  · linear_combination t^3*x - h*(p i).u*C - h*(p i).v*D

end
end PairBound.Modular
