import BudgetMirrorBill
import SlopeRate

/-! There are h possible completed sums, independently of the number
of smaller omissions. Discard the short interval immediately below
each of these sums. The total discarded length has a power saving. -/
namespace Budget.Mirror
open Finset Real Filter BinaryLayer PowerStatement
open scoped Classical
noncomputable section
variable {h n t : ℕ} {δ : ℝ} {E : ℕ → Prop}

def cut (δ : ℝ) (h : ℕ) := ⌈(1-δ)*h⌉₊

lemma cut_le (dp : 0 < δ) (h : ℕ) : cut δ h ≤ h := by
  apply Nat.ceil_le.mpr
  exact mul_le_of_le_one_left (by positivity) (by linarith)

lemma cut_tail (δ : ℝ) (h : ℕ) : (h:ℝ)-cut δ h ≤ δ*h := by
  have e : (1-δ)*h ≤ (cut δ h:ℝ) := Nat.le_ceil _
  linarith

lemma cut_width (ds : δ < 1) (h : ℕ) :
    (2:ℝ)^(cut δ h+1) ≤ 4*((2:ℝ)^h)^(1-δ) := by
  have d := sub_pos.mpr ds
  have e : (cut δ h:ℝ) < (1-δ)*h+1 := Nat.ceil_lt_add_one (by positivity)
  have high : (↑(cut δ h+1):ℝ) ≤ (2:ℝ) + h*(1-δ) := by push_cast;linarith
  have u := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) high
  rwa [rpow_natCast,rpow_add (by norm_num),rpow_natCast_mul (by norm_num),
    show (2:ℝ)^(2:ℝ) = 4 by norm_num] at u

lemma height (m : n ∈ Ioc (2^h) (2^(h+1))) (odd : Odd n) : H n = h := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp m
  apply Nat.log_eq_of_pow_le_of_lt_pow lo.le
  refine lt_of_le_of_ne hi ?_
  intro e
  rw [e,pow_succ,Nat.odd_iff] at odd
  omega

lemma band_cost (hp : 0 < h) (t : ℕ)
    (gap : ∀ n ∈ Ioc (2^h) (2^(h+1)), E n → ¬separated h n t) :
    Probe.band E h ≤ (h:ℝ)*(2:ℝ)^(t+1) := by
  let F (s : Finset ℕ) := (range (2^(t+1))).image (fun j => value s - j)
  have sub : (Ioc (2^h) (2^(h+1))).filter E ⊆ (layer h (h-1)).biUnion F := by
    intro n hn
    obtain ⟨m,bad⟩ := mem_filter.mp hn
    have g := gap n m bad
    unfold separated at g
    push Not at g
    obtain ⟨s,hs,le,lt⟩ := g
    exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr
      ⟨value s-n,mem_range.mpr lt,Nat.sub_sub_self le⟩⟩
  have each (s : Finset ℕ) (_ : s ∈ layer h (h-1)) : (F s).card ≤ 2^(t+1) :=
    card_image_le.trans_eq (card_range _)
  have a := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
  rw [sum_const,smul_eq_mul,layer_card,Nat.choose_symm hp,Nat.choose_one_right] at a
  unfold Probe.band
  exact_mod_cast a

lemma save (dp : 0 < δ) (ds : δ < 1)
    (gap : ∀ᶠ h : ℕ in atTop, ∀ n ∈ Ioc (2^h) (2^(h+1)), E n → ¬separated h n (cut δ h)) :
    ExceptionQuestion.saving (Probe.total E) := by
  refine ⟨1-δ/2,by linarith,Slope.global (C:=4) (by norm_num) (by linarith) ?_⟩
  filter_upwards [gap,Slope.absorb 1 (half_pos dp),eventually_gt_atTop 0] with h g reserve hp
  have le : (h:ℝ) ≤ ((2:ℝ)^h)^(δ/2) := by rw [pow_one] at reserve;linarith only [reserve]
  apply (band_cost hp _ g).trans
  apply (mul_le_mul le (cut_width ds h) (by positivity) (by positivity)).trans_eq
  rw [show 1-δ/2=δ/2+(1-δ) by ring,rpow_add (by positivity)]
  ring

#print axioms save

end
end Budget.Mirror
