import TwinZero
import FormAll

/-! Linear and quadratic projective graphs. We count the levels of the
homogeneous form determined by a graph and the shift equation. -/
namespace PairBound.Twins
open Binary

def xy (p : Point) : Vec := (p.u,p.v)
def maps (A B : Fn) (p : Point) := p.r*B (xy p) = p.s*A (xy p)
def derived (A B : Fn) (z : Vec) := z.1^2*B z - z.2^2*A z

lemma hom_derived {A B : Fn} {n : ℕ} (ha : Hom n A) (hb : Hom n B) :
    Hom (2+n) (derived A B) :=
  ((fst.power 2).mul hb).sub ((snd.power 2).mul ha)

lemma values {p : Point} {h : ℤ} {A B : Fn} (m : maps A B p) (e : eqn false p = h) :
    derived A B (xy p)*p.s = h*B (xy p) ∧
    derived A B (xy p)*p.r = h*A (xy p) := by
  change p.u^2*p.s-p.v^2*p.r = h at e
  unfold maps at m
  rw [← e]
  unfold derived
  change (p.u^2*B (xy p)-p.v^2*A (xy p))*p.s = _ ∧
    (p.u^2*B (xy p)-p.v^2*A (xy p))*p.r = _
  constructor
  · linear_combination p.v^2*m
  · linear_combination p.u^2*m

def left (f : Form) (z : Vec) := f.x z.1 z.2
def right (f : Form) (z : Vec) := f.y z.1 z.2
def proper (f : Form) := ¬(f.a = 0 ∧ f.b = 0 ∧ f.c = 0 ∧ f.d = 0)

lemma hom_left (f : Form) : Hom 1 (left f) := lin f.a f.b
lemma hom_right (f : Form) : Hom 1 (right f) := lin f.c f.d

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (f : Quad) (z : Vec) := f.a*z.1^2+f.b*z.1*z.2+f.c*z.2^2

def Quad.small (f : Quad) (Z : ℕ) := f.a.natAbs ≤ Z ∧ f.b.natAbs ≤ Z ∧ f.c.natAbs ≤ Z

lemma Quad.hom (f : Quad) : Hom 2 f.eval := by
  refine ⟨_,_,lin f.a f.b,lin 0 f.c,fun z => ?_⟩
  unfold Quad.eval
  ring

lemma Quad.all_zero {f : Quad} (h : ∀ z, f.eval z = 0) :
    f.a = 0 ∧ f.b = 0 ∧ f.c = 0 := by
  have a := h (1,0)
  have c := h (0,1)
  have b := h (1,1)
  simp [eval] at a b c
  exact ⟨a,by omega,c⟩

def qm (f g : Quad) := maps f.eval g.eval
def graph (f g : Quad) := derived f.eval g.eval
def valid (f g : Quad) := (∃ z, f.eval z ≠ 0) ∨ (∃ z, g.eval z ≠ 0)

lemma reduce4 {p : Point} {f : Form} {h : ℤ} (m : maps (left f) (right f) p)
    (e : eqn false p = h) :
    derived (left f) (right f) (xy p) ∣ h^2*f.det := by
  change p.u^2*f.y p.u p.v - p.v^2*f.x p.u p.v ∣ _
  rw [← direct]
  exact divides_direct m e

lemma any_proper {f : Form} (ne : proper f) :
    (∃ z, left f z ≠ 0) ∨ (∃ z, right f z ≠ 0) := by
  by_contra! all
  apply ne
  simpa [left,right,Form.x,Form.y] using
    And.intro (all.1 (1,0)) (And.intro (all.1 (0,1)) (And.intro (all.2 (1,0)) (all.2 (0,1))))

end PairBound.Twins
