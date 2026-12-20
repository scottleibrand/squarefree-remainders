import TwinWeight
import TwinQuarticSize
import ModDirection

/-! Summing over exceptional lines globally. The main loss from directions
is the square root of the product bound. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

lemma spread {C : ℕ} (f : ι → ℤ) (n0 : 0 < n) (cap : n ≤ C)
    (pos : ∀ i ∈ S, 0 < f i) (hi : ∀ i ∈ S, (f i).natAbs ≤ C)
    (step : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → n ≤ (f j-f i).natAbs) :
    S.card*n ≤ 2*C := by
  let g := fun i => (f i).natAbs/n
  have maps : Set.MapsTo g ↑S ↑(range (C/n+1)) :=
    fun i a => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hi i a)))
  have inj : Set.InjOn g ↑S := by
    intro i a j b e
    by_contra ne
    exact (step i a j b ne).not_gt
      (Modular.close n0 (pos j b).le (pos i a).le e.symm)
  have c := card_le_card_of_injOn g maps inj
  rw [card_range] at c
  apply (Nat.mul_le_mul_right n c).trans
  rw [add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self C n) cap

variable {a b t : ℤ}

structure Direction (D E R : ℕ) (a b : ℤ) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  cop : IsCoprime a b
  da : a.natAbs ≤ R*D
  eb : b.natAbs ≤ R*E

lemma line_cost (inj : Set.InjOn (xy ∘ p) ↑S) (ar : ∀ i ∈ S, Range D E R X (p i))
    (z : Direction D E R a b) (l : ∀ i ∈ S, b*(p i).u-a*(p i).v = t) :
    S.card ≤ Nat.sqrt (4*R^2*D*E/(a*b).natAbs) := by
  have step (i) (u : i ∈ S) (j) (v : j ∈ S) (ne : i ≠ j) :=
    parallel z.cop (l i u) (l j v) (fun e => ne (inj u v e))
  have r := spread (fun i => (p i).u) (Int.natAbs_pos.mpr z.an) z.da
    (fun i hi => (ar i hi).up) (fun i hi => (ar i hi).ud)
    (by
      intro i hi j hj ne
      obtain ⟨k,kn,uk,_⟩ := step i hi j hj ne
      rw [← uk,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn))
  have s := spread (fun i => (p i).v) (Int.natAbs_pos.mpr z.bn) z.eb
    (fun i hi => (ar i hi).vp) (fun i hi => (ar i hi).ve)
    (by
      intro i hi j hj ne
      obtain ⟨k,kn,_,vk,_⟩ := step i hi j hj ne
      rw [← vk,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn))
  rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr (mul_ne_zero z.an z.bn)),
    Int.natAbs_mul]
  calc
    _ = S.card*a.natAbs*(S.card*b.natAbs) := by ring
    _ ≤ _ := (Nat.mul_le_mul r s).trans_eq (by ring)

def Bad (x : Point) (D E R Z : ℕ) (tt : ℕ → Finset ℤ) :=
  ∃ a b t : ℤ, Direction D E R a b ∧ (a*b).natAbs ≤ Z ∧ t ∈ tt (a*b).natAbs ∧
    b*x.u-a*x.v = t

end PairBound.Twins
