import Signed
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def J (b c : ℝ) := 12*(1-2*b) - cap*(1-b-c)
def H (a c d : ℝ) := 12*max 0 (1-2*d) - cap*(1-a-c)

/-- The five alternatives are tested only at rational endpoints. -/
inductive CompCell (a b c d v : ℝ) : Prop
| empty (he : 1/2 ≤ a ∨ 1 ≤ a+c) (hv : v ≤ 0)
| skip (less : d ≤ a) (hv : v ≤ 0)
| rebate (less : d ≤ a) (sep : 1 ≤ a+2*c) (pos : 0 ≤ v) (val : v*d ≤ J b c)
| full (all : b ≤ c) (fit : b+d ≤ 1) (u : v*c ≤ H a c d) (w : v*d ≤ H a c d)
| partialRow (neg : v ≤ 0) (u : v*c ≤ H a c d)

lemma switch_test {p q a b c d : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo c d)
    (less : d ≤ a) (sep : 1 ≤ a+2*c) (pay : 0 ≤ J b c) :
    q ∈ switchSet p := by
  unfold J cap at pay
  exact ⟨by linarith [hp.1,hq.1],by linarith [hp.1,hq.2],
    by linarith [hp.2,hq.1]⟩

lemma comp_nonneg {p q : ℝ} (hm : moment ≤ cap) (lt : q < p) : 0 ≤ comp p q := by
  unfold comp
  by_cases h : q ∈ pairDomain p
  · rw [indicator_of_mem h,compensation,max_eq_left lt.le]
    refine div_nonneg ?_ h.2.1.le
    have u := mul_le_mul_of_nonneg_left hm (sub_pos.mpr h.2.2).le
    rcases h.1 with a|a
    · exact False.elim (lt.not_ge (le_of_lt a))
    unfold cap at u
    linarith [a.2.2,le_max_right 0 (1-2*p)]
  rw [indicator_of_notMem h]

theorem CompCell.sound {p q a b c d v : ℝ} (cert : CompCell a b c d v)
    (hm : moment ≤ cap) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo c d)
    (c0 : 0 < c) : v ≤ comp p q := by
  have q0 := c0.trans hq.1
  have low (r : p ≤ q) (k : q ∈ pairDomain p) (w : v*q ≤ H a c d) : v ≤ comp p q := by
    rw [comp,indicator_of_mem k,compensation,le_div_iff₀ q0]
    rw [max_eq_right r]
    refine w.trans (sub_le_sub (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (by linarith [hq.2])) (by norm_num)) ?_)
    rw [mul_comm cap]
    exact mul_le_mul (by linarith [hp.1,hq.1]) hm moment_nn (by linarith [k.2.2,hp.1,hq.1])
  cases cert with
  | empty h hv =>
    have ne : q ∉ pairDomain p := by
      intro k
      rcases h with h|h
      · rcases k.1 with u|u
        · change p < q at u; linarith [hp.1,k.2.2]
        linarith [hp.1,k.2.2,u.2.2]
      linarith [hp.1,hq.1,k.2.2]
    rw [comp,indicator_of_notMem ne]; exact hv
  | skip less hv => exact hv.trans (comp_nonneg hm (by linarith [hp.1,hq.2]))
  | rebate less sep pos val =>
    have sw := switch_test hp hq less sep ((mul_nonneg pos (q0.trans hq.2).le).trans val)
    by_cases k : q ∈ pairDomain p
    · rw [comp,indicator_of_mem k,compensation,le_div_iff₀ q0,max_eq_left sw.2.1.le]
      have y := mul_le_mul_of_nonneg_left hq.2.le pos
      have u := mul_le_mul_of_nonneg_left hm (sub_pos.mpr k.2.2).le
      unfold J cap at val
      unfold cap at u
      linarith [hp.2,hq.1,le_max_right 0 (1-2*p)]
    have a' : 1-p ≤ q := le_of_not_gt fun l => k ⟨Or.inr sw,q0,l⟩
    unfold J cap at val
    have t := mul_nonneg pos (q0.trans hq.2).le
    exfalso
    linarith [hp.2,hq.1,sw.2.1]
  | full all fit u w =>
    apply low (by linarith [hp.2,hq.1]) ⟨Or.inl (show p < q by linarith [hp.2,hq.1]),q0,by linarith [hp.2,hq.2]⟩
    rcases le_total v 0 with t|t
    · exact (mul_le_mul_of_nonpos_left hq.1.le t).trans u
    exact (mul_le_mul_of_nonneg_left hq.2.le t).trans w
  | partialRow neg u =>
    rcases le_or_gt p q with r|r
    case inr => exact neg.trans (comp_nonneg hm r)
    by_cases k : q ∈ pairDomain p
    · exact low r k ((mul_le_mul_of_nonpos_left hq.1.le neg).trans u)
    rw [comp,indicator_of_notMem k]
    exact neg

#print axioms CompCell.sound
end Peaks
