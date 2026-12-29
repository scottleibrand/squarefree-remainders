import AccountingGrid
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

structure Row (a b v d : ℝ) where
  sw : Bool
  l : ℝ
  u : ℝ
  left : l ≤ a
  right : b ≤ u
  av : ℝ
  ad : ℝ
  mv : ℝ
  md : ℝ
  marks : Marks sw l u mv md
  baseline : Base a b av ad sw
  value : v ≤ av+mv
  loss : ad+md ≤ d

theorem Row.sound {a b v d p : ℝ} (r : Row a b v d)
    (hm : moment ≤ cap) (hp : p ∈ Ioo a b) (h : p ∈ Ioo (0:ℝ) 1) :
    Cash v d ≤ leading 1 gain p := by
  have hp' : p ∈ Ioo r.l r.u := ⟨r.left.trans_lt hp.1,hp.2.trans_le r.right⟩
  have hb := h.1.trans hp.2
  have m := r.marks.sound hm hp' h
  have nn := charge_pos (sub_pos.mpr h.2) (chosen_safe r.sw p).2
  have k : Cash r.mv r.md*b ≤ 4*charge (1-p) (chosen r.sw p) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hb.trans_le r.right)] at m
    rcases le_total 0 (Cash r.mv r.md) with u|u
    · exact (mul_le_mul_of_nonneg_left r.right u).trans m
    exact (mul_nonpos_of_nonpos_of_nonneg u hb.le).trans (by positivity)
  have z := cash_mono hm r.value r.loss
  have e := r.baseline.sound hm hp h
  have t : Cash v d ≤ Cash r.av r.ad + Cash r.mv r.md := by
    unfold Cash at z ⊢; linarith only [z]
  have p0 := gain_pos.leading_nn h
  apply le_of_mul_le_mul_right _ hb
  exact (mul_le_mul_of_nonneg_right t hb.le).trans (by
    rw [add_mul,mul_comm (leading 1 gain p)]
    exact (add_le_add le_rfl k).trans (e.trans (mul_le_mul_of_nonneg_right hp.2.le p0)))

structure ProofGrid where
  n : ℝ
  hn : 0 < n
  I : Finset ℕ
  A : ℕ → ℝ
  B : ℕ → ℝ
  fits : ∀ i ∈ I, 1/n ≤ L n i ∧ U n i ≤ 1
  rows : ∀ i ∈ I, Row (L n i) (U n i) (n*A i) (n*B i)
  enough : cap - 3 < ∑ i ∈ I, A i
  contraction : ∑ i ∈ I, B i ≤ 1

theorem ProofGrid.moment_gt (g : ProofGrid) : 4.195 < moment := by
  by_contra! h
  have c : moment ≤ cap := h
  have f (i : ℕ) (hi : i ∈ g.I) : cell g.n i ⊆ Ioo (1/g.n) 1 :=
    Ioo_subset_Ioo (g.fits i hi).1 (g.fits i hi).2
  have z := grid_row g.hn g.I (fun i => Cash (g.A i) (g.B i)) zero_lt_one gain_safe gain_pos f
  rw [initial_gain] at z
  have u := z fun i hi p hp => by
    have s := f i hi hp
    have t := (g.rows i hi).sound c hp
      ⟨(one_div_pos.mpr g.hn).trans s.1,s.2⟩
    simpa only [Cash,mul_sub,mul_assoc] using t
  have k := (cash_sum c (le_refl (∑ i ∈ g.I, g.A i)) g.contraction).trans u
  unfold Cash gap at k
  linarith only [k,g.enough]

theorem ProofGrid.lower (g : ProofGrid) : 0.425 < moment / Real.pi^2 := by
  rw [lt_div_iff₀ (by positivity)]
  have m := g.moment_gt
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  linarith only [m,p]

#print axioms Row.sound
#print axioms ProofGrid.moment_gt
#print axioms ProofGrid.lower
end Peaks
