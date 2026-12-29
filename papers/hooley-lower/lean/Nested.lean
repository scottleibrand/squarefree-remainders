import GridRow
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

/-- A cell is paid by the same construction on the residual problem.
The denominator is accumulated in the child's obligation. -/
inductive Pays : ℝ → (State → ℝ) → ℝ → Prop
| leaf {s : ℝ} {F : State → ℝ} {v : ℝ} (h : v ≤ charge s F) : Pays s F v
| row {s n : ℝ} {F : State → ℝ} {v : ℝ}
    (hn : 0 < n) (I : Finset ℕ) (a : ℕ → ℝ)
    (fits : ∀ k ∈ I, cell n k ⊆ Ioo (1/n) s)
    (total : v ≤ ∑ k ∈ I, a k)
    (children : ∀ k ∈ I, ∀ p ∈ cell n k, Pays (s-p) (before p F) (n*a k*p/4)) :
    Pays s F v

theorem Pays.sound {s : ℝ} {F : State → ℝ} {v : ℝ} (h : Pays s F v)
    (hs : 0 < s) (hf : Safe F) (nn : positiveScore F) : v ≤ charge s F := by
  induction h with
  | leaf h => exact h
  | @row s n F v hn I a fits total _ ih =>
    refine total.trans (grid_row hn I a hs hf nn fits ?_)
    intro k hk p hp
    have m := fits k hk hp
    have pos := lt_trans (by positivity : (0:ℝ) < 1/n) m.1
    rw [leading, le_div_iff₀ pos]
    linarith only [ih k hk p hp (sub_pos.mpr m.2) (hf.beforeS p) (nn.step p)]

def offer (s : ℝ) (ps : List ℝ) (x : ℝ) :=
  max (s*moment) (score s ps x x) - score s ps (1/2) (1/2)

theorem triple_leaf {p q z x v : ℝ} (hq : q ≤ p) (hz : z ≤ q)
    (hs : 0 < 1-p-q-z) (gap : 1-p-q-z ≤ z)
    (h : 64*v ≤ offer (1-p-q-z) [p,q,z] x) :
    Pays (1-p-q-z) (before z (before q (before p gain))) v := by
  apply Pays.leaf
  have w := h.trans (peak_options hs _ x)
  norm_num only [List.length_cons, List.length_nil] at w
  change 64*v ≤ dens3 p q z at w
  rw [← triple_order hq hz hs gap] at w
  linarith only [w]

theorem switch_leaf {p q z x v : ℝ} (hq : q ∈ switchSet p) (hz : z ≤ q)
    (hs : 0 < 1-p-q-z) (gap : 1-p-q-z ≤ z)
    (h : 64*v ≤ offer (1-p-q-z) [p,q,z] x) :
    Pays (1-p-q-z) (before z (before q (recover p (switchSet p)))) v := by
  apply Pays.leaf
  have w := h.trans (peak_options hs _ x)
  norm_num only [List.length_cons, List.length_nil] at w
  change 64*v ≤ dens3 p q z at w
  rw [← switch_order hq hz hs gap] at w
  linarith only [w]

theorem four_leaf {p q z j x v : ℝ} (hq : q ≤ p) (hz : z ≤ q) (hj : j ≤ z)
    (hs : 0 < 1-p-q-z-j) (gap : 1-p-q-z-j ≤ j)
    (h : 256*v ≤ offer (1-p-q-z-j) [p,q,z,j] x) :
    Pays (1-p-q-z-j) (before j (before z (before q (before p gain)))) v := by
  apply Pays.leaf
  have w := h.trans (peak_options hs _ x)
  norm_num only [List.length_cons, List.length_nil] at w
  change 256*v ≤ dens4 p q z j at w
  rw [← four_order hq hz hj hs gap] at w
  linarith only [w]

#print axioms Pays.sound
#print axioms triple_leaf
#print axioms switch_leaf
#print axioms four_leaf
end Peaks
