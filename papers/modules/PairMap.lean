import PairLines

/-! Cross ratios determine a single integral projective map in a bin.
No assumption on the content of the pairs is required. -/
namespace PairBound
open Finset

def du (p q : Point) := p.u*q.v-q.u*p.v
def dv (p q : Point) := p.r*q.s-q.r*p.s

def cross (z p q r : Point) :=
  du z p * du q r * dv z r * dv q p - du z r * du q p * dv z p * dv q r

lemma cross_swap (z p q r : Point) :
    cross z.swap p.swap q.swap r.swap = -cross z p q r := by
  unfold cross
  change dv z p * dv q r * du z r * du q p - dv z r * dv q p * du z p * du q r = _
  ring

def A₁ (p q r : Point) := du q r * dv q p
def A₂ (p q r : Point) := du q p * dv q r

def linking (p q r : Point) : Form :=
  let M := A₁ p q r
  let N := A₂ p q r
  ⟨M*p.v*r.r-N*r.v*p.r, -M*p.u*r.r+N*r.u*p.r,
    M*p.v*r.s-N*r.v*p.s, -M*p.u*r.s+N*r.u*p.s⟩

lemma linking_det (p q r : Point) :
    (linking p q r).det = A₁ p q r * A₂ p q r * du p r * dv p r := by
  unfold Form.det linking
  dsimp only
  conv => rhs; unfold du dv
  ring

lemma linking_maps {z p q r : Point} (h : cross z p q r = 0) :
    (linking p q r).maps z := by
  have e : A₁ p q r * du z p * dv z r - A₂ p q r * du z r * dv z p = 0 := by
    unfold A₁ A₂
    rw [← h]
    unfold cross
    ring
  unfold Form.maps Form.x Form.y linking
  dsimp only
  unfold du dv at e
  linear_combination e

variable {ι : Type} {p : ι → Point} {S : Finset ι} {Z : ℕ}

def flat (p : ι → Point) (S : Finset ι) :=
  ∀ z ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, cross (p z) (p a) (p b) (p c) = 0

def wedges (p : ι → Point) (S : Finset ι) (Z : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, (du (p i) (p j)).natAbs ≤ Z ∧ (dv (p i) (p j)).natAbs ≤ Z

theorem link (n : 2 < S.card) (inj : simple p S)
    (inj' : simple (Point.swap ∘ p) S) (f : flat p S) (g : wedges p S Z) :
    ∃ m : Form, m.det ≠ 0 ∧ m.det.natAbs ≤ Z^6 ∧ ∀ i ∈ S, m.maps (p i) := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp n
  refine ⟨linking (p a) (p b) (p c),?_,?_,fun i hi => linking_maps (f i hi a ha b hb c hc)⟩
  · have nz {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) :
        du (p i) (p j) ≠ 0 ∧ dv (p i) (p j) ≠ 0 :=
      ⟨fun e => ij (inj i hi j hj (sub_eq_zero.mp e)),
       fun e => ij (inj' i hi j hj (sub_eq_zero.mp e))⟩
    have L := nz hb ha ab.symm
    have M := nz hb hc bc
    have N := nz ha hc ac
    rw [linking_det,A₁,A₂]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero M.1 L.2)
      (mul_ne_zero L.1 M.2)) N.1) N.2
  · have L := g b hb a ha
    have M := g b hb c hc
    have N := g a ha c hc
    simp only [linking_det,A₁,A₂,Int.natAbs_mul]
    rw [show Z^6 = Z*Z*(Z*Z)*Z*Z by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul M.1 L.2)
      (Nat.mul_le_mul L.1 M.2)) N.1) N.2

end PairBound
