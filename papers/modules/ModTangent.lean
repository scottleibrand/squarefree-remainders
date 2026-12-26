import ModSpecial

/-! Three congruent points on a homogeneous cubic level. The gradient
controls both differences modulo P². Euler's identity then gives a
P³ divisor of the signed area whenever P is coprime to 3K. -/
namespace PairBound.Modular

def sx (g : Cubic) (x : Point) := 3*g.a*x.u^2 + 2*g.b*x.u*x.v + g.c*x.v^2
def sy (g : Cubic) (x : Point) := g.b*x.u^2 + 2*g.c*x.u*x.v + 3*g.d*x.v^2

lemma euler (g : Cubic) (x : Point) :
    x.u*sx g x + x.v*sy g x = 3*g.eval x.u x.v := by
  unfold sx sy Cubic.eval
  ring

variable {g : Cubic} {P K : ℤ} {x y z : Point}

def near (P : ℤ) (x y : Point) := P ∣ y.u-x.u ∧ P ∣ y.v-x.v

lemma tangent (l : g.eval x.u x.v = g.eval y.u y.v) (n : near P x y) :
    P^2 ∣ sx g x*(y.u-x.u) + sy g x*(y.v-x.v) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := n
  refine ⟨-(g.a*u^2*(3*x.u+P*u)
    +g.b*(u^2*x.v+2*u*v*x.u+P*u^2*v)
    +g.c*(v^2*x.u+2*u*v*x.v+P*u*v^2)
    +g.d*v^2*(3*x.v+P*v)),?_⟩
  have a := sub_eq_iff_eq_add.mp hu
  have b := sub_eq_iff_eq_add.mp hv
  rw [a,b] at l ⊢
  unfold Cubic.eval at l
  unfold sx sy
  linear_combination -l

lemma wedge_tangent {A B d e f h : ℤ} (d₁ : P ∣ d) (e₁ : P ∣ e)
    (f₁ : P ∣ f) (h₁ : P ∣ h) (j : P^2 ∣ A*d+B*e) (k : P^2 ∣ A*f+B*h) :
    P^3 ∣ A*(d*h-f*e) ∧ P^3 ∣ B*(d*h-f*e) := by
  constructor
  · rw [show A*(d*h-f*e) = (A*d+B*e)*h-(A*f+B*h)*e by ring,pow_succ]
    exact dvd_sub (mul_dvd_mul j h₁) (mul_dvd_mul k e₁)
  · rw [show B*(d*h-f*e) = (A*f+B*h)*d-(A*d+B*e)*f by ring,pow_succ]
    exact dvd_sub (mul_dvd_mul k d₁) (mul_dvd_mul j f₁)

theorem area_dvd (cop : IsCoprime P (3*K)) (a : g.eval x.u x.v = K)
    (b : g.eval y.u y.v = K) (c : g.eval z.u z.v = K)
    (n : near P x y) (m : near P x z) : P^3 ∣ area x y z := by
  obtain ⟨l,r⟩ := wedge_tangent n.1 n.2 m.1 m.2
    (tangent (a.trans b.symm) n) (tangent (a.trans c.symm) m)
  apply (cop.pow_left (m:=3)).dvd_of_dvd_mul_left
  rw [← a,← euler,add_mul,mul_assoc,mul_assoc x.v]
  exact dvd_add (dvd_mul_of_dvd_right l x.u) (dvd_mul_of_dvd_right r x.v)

end PairBound.Modular
