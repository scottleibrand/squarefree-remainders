import TripleTranspose
namespace TripleCount
open Finset Real
noncomputable section

def stride (l : ℝ) := exp (-3*l)
def available (l : ℝ) (B : ℕ → ℝ) (i : ℕ) :=
  range ⌊(B i - l^4)/stride l⌋₊
def slotMass (B : ℕ → ℝ) (i : ℕ) := 1 - B i / B (i+1)
def atom (l : ℝ) (B : ℕ → ℝ) (i : ℕ) :=
  stride l * ((B i)⁻¹-(B (i+1))⁻¹)
def top (l : ℝ) (j : ℕ) := edge l (j+1)

lemma strPos (l : ℝ) : 0 < stride l := exp_pos _
lemma topEq (l : ℝ) (j : ℕ) : top l j = l^4 + ((j:ℝ)+1)*stride l := by
  simp [top,edge,stride]
lemma limitMark {l : ℝ} {B : ℕ → ℝ} {i j : ℕ} (h : j ∈ available l B i) :
    top l j ≤ B i := by
  have z := strPos l
  have a := Nat.le_floor_iff (a:=(B i-l^4)/stride l) (by
    have u := (Nat.floor_pos.mp (lt_of_le_of_lt (Nat.zero_le j) (mem_range.mp h)))
    linarith) |>.mp (Nat.succ_le_of_lt (mem_range.mp h))
  rw [Nat.cast_succ,le_div_iff₀ z] at a
  rw [topEq];linarith

lemma floorMass (l : ℝ) (B : ℕ → ℝ) (i : ℕ) :
    B i - (l^4 + stride l) ≤ ((available l B i).card:ℝ) * stride l := by
  have r := (div_lt_iff₀ (strPos l)).mp (Nat.lt_floor_add_one ((B i-l^4)/stride l))
  rw [available,card_range]
  linarith

variable {B : ℕ → ℝ}
lemma atomPos (pos : ∀ i, 0 < B i) (mono : Monotone B) (l : ℝ) (i : ℕ) :
    0 ≤ atom l B i :=
  mul_nonneg (strPos l).le (sub_nonneg.mpr (by
    simpa only [one_div] using one_div_le_one_div_of_le (pos i) (mono (Nat.le_succ i))))

lemma telescope (pos : ∀ i, 0 < B i) (mono : Monotone B) (l : ℝ)
    (S : Tiles) {y : ℝ} (hy : 0 < y) (lo : ∀ i ∈ S, y ≤ B i) :
    ∑ i ∈ S, atom l B i ≤ stride l * y⁻¹ := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty];exact mul_nonneg (strPos l).le (by positivity)
  let a := S.min' h
  let b := S.max' h + 1
  have sub : S ⊆ Ico a b := fun i hi => mem_Ico.mpr ⟨S.min'_le _ hi,
    Nat.lt_succ_of_le (S.le_max' _ hi)⟩
  have ab : a ≤ b := Nat.le_succ_of_le (S.le_max' _ (S.min'_mem h))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => atomPos pos mono l i)).trans ?_
  unfold atom
  rw [← mul_sum,sum_Ico_eq_sub _ ab,sum_range_sub' (fun i => (B i)⁻¹),sum_range_sub' (fun i => (B i)⁻¹),sub_sub_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (strPos l).le
  refine (sub_le_self _ (inv_nonneg.mpr (pos b).le)).trans ?_
  simpa only [one_div] using one_div_le_one_div_of_le hy (lo a (S.min'_mem h))

theorem column (pos : ∀ i, 0 < B i) (mono : Monotone B) {l : ℝ} (hl : 0 < l)
    (P : Tiles) (j : ℕ) :
    ∑ i ∈ clocks P (available l B) j, atom l B i ≤ log (top l j / edge l j) := by
  have pa : 0 < edge l j := by unfold edge;positivity
  have e : top l j = edge l j + stride l := by rw [topEq];unfold edge stride;ring
  have pb : 0 < top l j := by rw [e];exact add_pos pa (strPos l)
  refine (telescope pos mono l _ pb (fun i hi => limitMark (mem_filter.mp hi).2)).trans ?_
  have z := log_le_sub_one_of_pos (div_pos pa pb)
  rw [log_div pa.ne' pb.ne'] at z
  rw [log_div pb.ne' pa.ne',←div_eq_mul_inv,div_le_iff₀ pb]
  have v := mul_le_mul_of_nonneg_left z pb.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ pb.ne'] at v
  linarith

end
end TripleCount
#print axioms TripleCount.column

namespace TripleCount
open Finset Real
noncomputable section
def rate (l w : ℝ) (B : ℕ → ℝ) (i : ℕ) := (4*w + 2*stride l)/B i
def shrink (l : ℝ) (B : ℕ → ℝ) (i : ℕ) := (l^4+stride l)/B i

lemma retain (S : Tiles) (z : ℕ → ℝ) (lo : ∀ i ∈ S, 0 ≤ z i) (hi : ∀ i ∈ S, z i ≤ 1) :
    1 - ∑ i ∈ S, z i ≤ ∏ i ∈ S, (1-z i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [sum_insert h,prod_insert h]
    have p := lo i (mem_insert_self _ _)
    have q := hi i (mem_insert_self _ _)
    have a := fun j hj => lo j (mem_insert_of_mem hj)
    have g := mul_le_mul_of_nonneg_left (ih a (fun j hj => hi j (mem_insert_of_mem hj)))
      (sub_nonneg.mpr q)
    nlinarith only [g,mul_nonneg p (sum_nonneg a)]

variable {B : ℕ → ℝ}
lemma slotPos (pos : ∀ i, 0 < B i) (mono : Monotone B) (i : ℕ) : 0 ≤ slotMass B i :=
  sub_nonneg.mpr ((div_le_one (pos _)).mpr (mono (Nat.le_succ i)))

lemma atomCost (pos : ∀ i, 0 < B i) (mono : Monotone B) (l : ℝ) (i : ℕ) :
    slotMass B i * (1-shrink l B i) ≤ (available l B i).card * atom l B i := by
  have h := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (floorMass l B i)
    (pos i).le)) (slotPos pos mono i)
  have e : (B i - (l^4+stride l))/B i = 1-shrink l B i := by
    rw [sub_div,div_self (pos i).ne',shrink]
  rw [e] at h
  refine h.trans_eq ?_
  unfold slotMass atom
  have a := pos i
  have b := pos (i+1)
  field_simp

end
end TripleCount
#print axioms TripleCount.atomCost
