import TwinPure

/-! Identities and the arithmetic restriction on a cubic pure level.
The two large coordinates need not be prime. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {f : Form} {t a b : ℤ} {x : Point}

lemma cubic_coeff (e : constantLine (derived (left f) (right f)) 3 K (a,b) t) :
    t^3*f.c = K*b^3 ∧ t^3*f.d = -3*K*b^2*a ∧
    t^3*f.a = -3*K*b*a^2 ∧ t^3*f.b = K*a^3 := by
  have j := e (1,0)
  have k := e (0,1)
  have l := e (1,1)
  have m := e (1,-1)
  simp [derived,left,right,Form.x,Form.y,wedge] at j k l m
  refine ⟨by linear_combination j,?_,?_,by linear_combination -k⟩
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination l - m - 2*k
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination 2*j - l - m

lemma cubic_eval (kn : K ≠ 0)
    (e : constantLine (derived (left f) (right f)) 3 K (a,b) t)
    (m : maps (left f) (right f) x) (eq : eqn false x = h)
    (lev : derived (left f) (right f) (xy x) = K) (line : b*x.u-a*x.v = t) :
    t^3*x.s = h*b^2*(3*t-2*b*x.u) ∧
    t^3*x.r = h*a^2*(a*x.v-3*b*x.u) := by
  obtain ⟨c,d,r,s⟩ := cubic_coeff e
  obtain ⟨y,z⟩ := values m eq
  rw [lev] at y z
  simp only [xy,right,left,Form.x,Form.y] at y z
  constructor <;> apply mul_left_cancel₀ kn
  · linear_combination t^3*y + h*x.u*c + h*x.v*d + 3*h*K*b^2*line
  linear_combination t^3*z + h*x.u*r + h*x.v*s

theorem cubic_intercept (cop : IsCoprime a b)
    (eq : eqn false x = h) (line : b*x.u-a*x.v = t)
    (y : t^3*x.s = h*b^2*(3*t-2*b*x.u))
    (z : t^3*x.r = h*a^2*(a*x.v-3*b*x.u)) :
    t ∣ 2*h^2*a*b := by
  have l : t ∣ b^2*(2*h*b*x.u) := by
    refine ⟨3*h*b^2-t^2*x.s,?_⟩
    linear_combination y
  have r : t ∣ a^2*(2*h*b*x.u) := by
    refine ⟨-h*a^2-t^2*x.r,?_⟩
    linear_combination z - h*a^2*line
  have u : t ∣ 2*h*b*x.u := by
    obtain ⟨i,j,k⟩ : IsCoprime (a^2) (b^2) := cop.pow_left.pow_right
    rw [← one_mul (2*h*b*x.u),← k,add_mul,mul_assoc i,mul_assoc j]
    exact dvd_add (dvd_mul_of_dvd_right r _) (dvd_mul_of_dvd_right l _)
  have v : t ∣ 2*h*a*x.v := by
    rw [show 2*h*a*x.v = 2*h*b*x.u - (2*h)*t by rw [← line];ring]
    exact dvd_sub u (dvd_mul_left ..)
  change x.u^2*x.s - x.v^2*x.r = h at eq
  rw [show 2*h^2*a*b = (2*h*b*x.u)*(a*x.u*x.s) - (2*h*a*x.v)*(b*x.v*x.r) by
    rw [← eq];ring]
  exact dvd_sub (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_left v _)

end PairBound.Twins
