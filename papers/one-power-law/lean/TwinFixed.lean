import TwinLevels

/-! Indefinite quadratic forms cover both the large cofactor range
and all constant projective graphs. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

def conic (s r : ℤ) (z : Vec) := z.1^2*s - z.2^2*r

lemma hom_conic (s r : ℤ) : Hom 2 (conic s r) :=
  hom_derived (constant r) (constant s)

lemma conic_regular {s r : ℤ} (a : 0 < s) (b : 0 < r) :
    sparse_pure p S 2 (conic s r) := by
  rintro K _ ⟨v,t,_,tn,e⟩
  have x := e (1,0)
  have y := e (0,1)
  simp [conic,wedge] at x y
  have tp := sq_pos_of_ne_zero tn
  rcases le_total K 0 with k|k
  · have f := mul_nonpos_of_nonpos_of_nonneg k (sq_nonneg v.2)
    exact False.elim (by nlinarith [mul_pos tp a])
  have f := mul_nonneg k (sq_nonneg v.1)
  exact False.elim (by nlinarith [mul_pos tp b])

theorem fixed_ratio (b : Limits R J Z) (pos : Positions p S J)
    {s r : ℤ} (sp : 0 < s) (rp : 0 < r) (hn : h ≠ 0)
    (size : (h*s).natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, (p i).r*s = (p i).s*r) :
    S.card ≤ R^12 := by
  apply divisor_levels b pos (hom_conic s r) (by decide) (by decide)
    (conic_regular sp rp) (mul_ne_zero hn sp.ne') size
  exact fun i hi => ⟨(p i).s,(values (A:=fun _ => r) (B:=fun _ => s) (p:=p i)
    (same i hi) (eq i hi)).1.symm⟩

theorem fixed_cofactors (b : Limits R J Z) (pos : Positions p S J)
    {s r : ℤ} (sp : 0 < s) (rp : 0 < r) (hn : h ≠ 0) (size : h.natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, (p i).s = s ∧ (p i).r = r) : S.card ≤ R^10 := by
  apply small_level b pos (hom_conic s r) (by decide) (by decide)
    (conic_regular sp rp) hn size
  intro i hi
  rw [← (same i hi).1,← (same i hi).2]
  exact eq i hi

lemma flat_ratio {f : Form} {x y : Point} (d : f.det = 0)
    (a : maps (left f) (right f) x) (b : maps (left f) (right f) y)
    (l : right f (xy x) ≠ 0) (r : right f (xy y) ≠ 0) :
    x.r*y.s = x.s*y.r := by
  have e : left f (xy x)*right f (xy y) - right f (xy x)*left f (xy y) = 0 := by
    simp only [left,right,Form.x,Form.y,xy]
    unfold Form.det at d
    linear_combination (x.u*y.v-y.u*x.v)*d
  apply mul_right_cancel₀ (mul_ne_zero l r)
  unfold maps at a b
  linear_combination y.s*right f (xy y)*a - x.s*right f (xy x)*b + x.s*y.s*e

end PairBound.Twins
