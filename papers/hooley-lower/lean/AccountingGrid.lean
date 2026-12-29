import Marked
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

structure Correction (a b C : ℝ) where
  n : ℝ
  hn : 0 < n
  start : ℕ
  stop : ℕ
  ord : start ≤ stop
  left : L n start = 1/4
  right : L n stop = 5/8
  v : ℕ → ℝ
  bound : ∀ i ∈ Finset.Ico start stop, CompCell a b (L n i) (U n i) (v i)
  sum : C ≤ ∑ i ∈ Finset.Ico start stop, v i / n

theorem Correction.sound {a b C p : ℝ} (e : Correction a b C) (hm : moment ≤ cap)
    (hp : p ∈ Ioo a b) (h : p ∈ Ioo (3/8:ℝ) 1) :
    C ≤ ∫ q in pairDomain p, compensation p q := by
  obtain ⟨it,eq⟩ := comp_int h
  rw [← eq]
  have l := e.left
  have r := e.right
  unfold L at l r
  rw [← l,← r] at it ⊢
  apply e.sum.trans
  apply signed_rows e.hn e.ord it
  intro i hi q hq
  rw [mul_div_cancel₀ _ e.hn.ne']
  have h0 : 0 < L e.n i := by
    have k := (Finset.mem_Ico.mp hi).1
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (l ▸
      (show (e.start:ℝ)/e.n ≤ (i:ℝ)/e.n from div_le_div_of_nonneg_right
        (by exact_mod_cast k) e.hn.le))
  exact (e.bound i hi).sound hm hp hq h0

inductive Base (a b v d : ℝ) : Bool → Prop
| below (u : b ≤ 3/8) (zero : v ≤ 0) (nn : 0 ≤ d) : Base a b v d false
| above (l : 3/8 ≤ a) (C : ℝ) (cert : Correction a b C)
    (value : v*b ≤ (1-b)*cap - 12*max 0 (1-2*a) + C)
    (loss : 1-b ≤ d*b) : Base a b v d true

lemma Base.sound {a b v d p : ℝ} {sw : Bool} (e : Base a b v d sw)
    (hm : moment ≤ cap) (hp : p ∈ Ioo a b) (h : p ∈ Ioo (0:ℝ) 1)
    :
    Cash v d*b + 4*charge (1-p) (chosen sw p) ≤ p*leading 1 gain p := by
  cases e with
  | below _ zero nn =>
    rw [leading,mul_div_cancel₀ _ h.1.ne']
    have z := cash_mono hm zero nn
    have u : Cash v d ≤ 0 := by simpa [Cash] using z
    exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg u (h.1.trans hp.2).le)
  | above l C cert value loss =>
    have u : p ∈ Ioo (3/8:ℝ) 1 := ⟨l.trans_lt hp.1,h.2⟩
    have y := credit_le u
    unfold credit at y
    replace y := (div_le_iff₀ h.1).mp y
    rw [mul_comm (leading 1 gain p)] at y
    apply le_trans _ y
    refine add_le_add ?_ le_rfl
    have cc := cert.sound hm hp u
    have z := cash_mono hm value loss
    have f := mul_le_mul_of_nonneg_right (sub_le_sub_left hp.2.le (1:ℝ)) moment_nn
    have t := max_le_max (le_refl (0:ℝ)) (show 1-2*p ≤ 1-2*a by linarith [hp.1])
    unfold Cash gap at z ⊢
    linarith only [cc,z,f,t]

#print axioms Correction.sound
#print axioms Base.sound
end Peaks
