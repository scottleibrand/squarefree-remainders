import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integral algebra for two large square witnesses. The ratio pair
(u/v,r/s) satisfies u²s−v²r=h in direct orientation. After swapping
the two coordinates it instead satisfies vr²−us²=h. -/
namespace PairBound

structure Point where
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ

def Point.swap (p : Point) : Point := ⟨p.r,p.s,p.u,p.v⟩

def eqn (rev : Bool) (p : Point) : ℤ :=
  if rev then p.v*p.r^2 - p.u*p.s^2 else p.u^2*p.s - p.v^2*p.r

@[simp] lemma swapped (p : Point) : eqn true p.swap = eqn false p := by
  simp only [eqn,Point.swap,ite_true,Bool.false_eq_true,ite_false]
  ring

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Form.det (f : Form) := f.a*f.d - f.b*f.c
def Form.x (f : Form) (u v : ℤ) := f.a*u + f.b*v
def Form.y (f : Form) (u v : ℤ) := f.c*u + f.d*v
def Form.maps (f : Form) (p : Point) := p.r * f.y p.u p.v = p.s * f.x p.u p.v

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (g : Cubic) (u v : ℤ) : ℤ :=
  g.a*u^3 + g.b*u^2*v + g.c*u*v^2 + g.d*v^3

def Form.cubic (f : Form) (rev : Bool) : Cubic :=
  if rev then ⟨-f.c^2,f.a^2-2*f.c*f.d,2*f.a*f.b-f.d^2,f.b^2⟩
  else ⟨f.c,f.d,-f.a,-f.b⟩

lemma direct (f : Form) (u v : ℤ) :
    (f.cubic false).eval u v = u^2*f.y u v - v^2*f.x u v := by
  simp [Form.cubic,Cubic.eval,Form.y,Form.x]
  ring

lemma reverse (f : Form) (u v : ℤ) :
    (f.cubic true).eval u v = v*(f.x u v)^2 - u*(f.y u v)^2 := by
  simp [Form.cubic,Cubic.eval,Form.y,Form.x]
  ring

variable {h : ℤ} {p : Point} {f : Form}

lemma adj (f : Form) (u v : ℤ) :
    f.det*u = f.d*f.x u v - f.b*f.y u v ∧
    f.det*v = f.a*f.y u v - f.c*f.x u v := by
  unfold Form.det Form.x Form.y
  constructor <;> ring

theorem divides_direct (m : f.maps p) (e : eqn false p = h) :
    (f.cubic false).eval p.u p.v ∣ h^2*f.det := by
  let X := f.x p.u p.v
  let Y := f.y p.u p.v
  let F := (f.cubic false).eval p.u p.v
  change p.r*Y = p.s*X at m
  change p.u^2*p.s-p.v^2*p.r = h at e
  have a : F ∣ h*X := by
    refine ⟨p.r,?_⟩
    rw [← e,show F = p.u^2*Y-p.v^2*X from direct ..]
    linear_combination -p.u^2*m
  have b : F ∣ h*Y := by
    refine ⟨p.s,?_⟩
    rw [← e,show F = p.u^2*Y-p.v^2*X from direct ..]
    linear_combination -p.v^2*m
  have au : F ∣ h*f.det*p.u := by
    rw [mul_assoc,(adj f p.u p.v).1,mul_sub,mul_left_comm h f.d,mul_left_comm h f.b]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have av : F ∣ h*f.det*p.v := by
    rw [mul_assoc,(adj f p.u p.v).2,mul_sub,mul_left_comm h f.a,mul_left_comm h f.c]
    exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _)
  rw [show h^2*f.det = (h*f.det*p.u)*(p.u*p.s) - (h*f.det*p.v)*(p.v*p.r) by rw [← e];ring]
  exact dvd_sub (dvd_mul_of_dvd_left au _) (dvd_mul_of_dvd_left av _)

theorem divides_reverse (m : f.maps p) (e : eqn true p = h) :
    (f.cubic true).eval p.u p.v ∣ h^3*f.det^2 := by
  let X := f.x p.u p.v
  let Y := f.y p.u p.v
  let F := (f.cubic true).eval p.u p.v
  change p.r*Y = p.s*X at m
  change p.v*p.r^2-p.u*p.s^2 = h at e
  have a : F ∣ h*X^2 := by
    refine ⟨p.r^2,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination p.u*(p.r*Y+p.s*X)*m
  have b : F ∣ h*Y^2 := by
    refine ⟨p.s^2,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination p.v*(p.r*Y+p.s*X)*m
  have c : F ∣ h*(X*Y) := by
    refine ⟨p.r*p.s,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination (p.v*p.r*X+p.u*p.s*Y)*m
  have all (A B : ℤ) : F ∣ h*(A*X+B*Y)^2 := by
    rw [show h*(A*X+B*Y)^2 = h*X^2*A^2 + h*(X*Y)*(2*A*B)+h*Y^2*B^2 by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left c _))
      (dvd_mul_of_dvd_left b _)
  have id : h*f.det = (-f.c*p.r^2-f.d*p.s^2)*X + (f.a*p.r^2+f.b*p.s^2)*Y := by
    rw [← e,show (p.v*p.r^2 - p.u*p.s^2)*f.det =
      (f.det*p.v)*p.r^2-(f.det*p.u)*p.s^2 by ring,
      (adj f p.u p.v).1,(adj f p.u p.v).2]
    unfold X Y
    ring
  rw [show h^3*f.det^2 = h*(h*f.det)^2 by ring,id]
  exact all _ _

theorem divides {rev : Bool} (m : f.maps p) (e : eqn rev p = h) :
    (f.cubic rev).eval p.u p.v ∣ h^3*f.det^2 := by
  cases rev with
  | false =>
    rw [show h^3*f.det^2 = h^2*f.det*(h*f.det) by ring]
    exact dvd_mul_of_dvd_left (divides_direct m e) _
  | true => exact divides_reverse m e

end PairBound
