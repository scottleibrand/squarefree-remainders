import TwinCubic

/-! A pure quartic leaves an undetermined middle coefficient.
Taking two points on the same line eliminates it exactly. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {f g : Quad} {t a b : ℤ} {x y : Point}

lemma quartic_coeff (e : constantLine (graph f g) 4 K (a,b) t) :
    t^4*g.a = K*b^4 ∧ t^4*g.b = -4*K*b^3*a ∧
    t^4*f.b = 4*K*b*a^3 ∧ t^4*f.c = -K*a^4 := by
  have j := e (1,0)
  have k := e (0,1)
  have l := e (1,1)
  have m := e (1,-1)
  have r := e (2,1)
  have s := e (2,-1)
  simp [graph,derived,Quad.eval,wedge] at j k l m r s
  refine ⟨by linear_combination j,?_,?_,by linear_combination -k⟩
  · apply mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0)
    linear_combination r - s - 2*l + 2*m
  apply mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0)
  linear_combination r - s - 8*l + 8*m

def pairDiff (w x r v : ℤ) := w*v^2-x*r^2
def divided (t a r v : ℤ) := (v-r)*(t*(r+v)-2*a*r*v)

lemma eliminate {C u v r s a b t : ℤ} (tn : t ≠ 0) (kn : K ≠ 0)
    (l : K*t^4*u = h*K*b^2*t*(t-2*a*r)+C*r^2)
    (m : K*t^4*v = h*K*b^2*t*(t-2*a*s)+C*s^2) :
    t^3*pairDiff u v r s = h*b^2*divided t a r s := by
  apply mul_left_cancel₀ (mul_ne_zero kn tn)
  unfold pairDiff divided
  linear_combination s^2*l-r^2*m

lemma quartic_point (e : constantLine (graph f g) 4 K (a,b) t)
    (m : qm f g x) (eq : eqn false x = h)
    (lev : graph f g (xy x) = K) (line : b*x.u-a*x.v = t) :
    K*t^4*x.s = h*K*b^2*t*(t-2*a*x.v) +
      h*(t^4*g.c-3*K*a^2*b^2)*x.v^2 ∧
    K*(-t)^4*x.r = (-h)*K*a^2*(-t)*(-t-2*b*x.u) +
      h*(t^4*f.a+3*K*a^2*b^2)*x.u^2 := by
  obtain ⟨d,j,l,c⟩ := quartic_coeff e
  obtain ⟨r,s⟩ := values m eq
  unfold graph at lev
  rw [lev] at r s
  simp only [xy,Quad.eval] at r s
  constructor
  · linear_combination t^4*r + h*x.u^2*d + h*x.u*x.v*j +
      h*K*b^2*(b*x.u-3*a*x.v+t)*line
  linear_combination t^4*s + h*x.u*x.v*l + h*x.v^2*c +
    h*K*a^2*(-t-3*b*x.u+a*x.v)*line

theorem quartic_pair (tn : t ≠ 0) (kn : K ≠ 0)
    (e : constantLine (graph f g) 4 K (a,b) t)
    (m : qm f g x) (m' : qm f g y) (eq : eqn false x = h) (eq' : eqn false y = h)
    (l : graph f g (xy x) = K) (l' : graph f g (xy y) = K)
    (line : b*x.u-a*x.v = t) (line' : b*y.u-a*y.v = t) :
    t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v ∧
    (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u := by
  obtain ⟨u,v⟩ := quartic_point e m eq l line
  obtain ⟨u',v'⟩ := quartic_point e m' eq' l' line'
  exact ⟨eliminate tn kn u u',eliminate (neg_ne_zero.mpr tn) kn v v'⟩

end PairBound.Twins
