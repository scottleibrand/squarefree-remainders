import ScreenLow

/-! In the addition direction we count all large-square hits by the
same reflected rows used for the asymptotic constant. -/
namespace Screen
open ScreenStatement Finset Spread Representation Filter Real
open scoped Classical
noncomputable section
variable {B n L H j m r R y : ℕ} {δ : ℝ}

lemma up_rows (b : 2 ≤ B) (le : H ≤ L) (m y : ℕ) :
    total H (m+1) (up B y) ≤ ∑ w ∈ tuples H m, PlusRow.tally B L (y+shift w) := by
  rw [total,tuples_sum,sum_comm]
  apply sum_le_sum
  intro w _
  let f := PlusRow.hit B L (2^L+(y+shift w))
  have e : PlusRow.tally B L (y+shift w) = ∑ i ∈ range L, flag (f i) := by
    rw [PlusRow.tally,PlusRow.struck,flag_sum,size]
  rw [e]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => nn _))
  apply sum_le_sum
  intro i hi
  by_cases ok : up B y ((1+i)::w)
  · rw [yes ok]
    obtain ⟨p,gt,pr,d⟩ := ok
    have hit : f i := by
      refine ⟨p,⟨pr,by omega⟩,gt,?_⟩
      rw [PlusRow.plusHit ((mem_range.mp hi).trans_le le)]
      rwa [shift_cons,add_comm (2^(1+i)),← add_assoc] at d
    rw [yes hit]
  rw [no ok]
  exact nn _

open PlusRow (height wide pad pad_ge tally_bound)

theorem plus_hits (t : Tail r B δ) (b : 2 ≤ B) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (big : 2^(2*R) ≤ H) (cap : r+2 ≤ H)
    (yp : 0 < y) (le : y ≤ 2^(H+1)) (good : ¬PlusRow.unusual B δ H r y) :
    total H (r+1) (up B y) ≤ 12*δ*(H:ℝ)^(r+1) := by
  let L := height H r
  have hl : H ≤ L := Nat.le_add_right ..
  have hi : L ≤ 2*H := by unfold L height;omega
  have yl := wide H r le
  have fit (w) (h : w ∈ tuples H r) : y+shift w < 2^L :=
    (Nat.add_le_add_left (size_shift h).1 _).trans_lt yl
  have legal (w) (h : w ∈ tuples H r) : shift w ≤ pad B L-y := by
    have := (fit w h).le.trans (pad_ge B L)
    omega
  have cost := total_weight t le_rfl legal
  let x := pad B L-y
  have bound (w) (hw : w ∈ tuples H r) :=
    tally_bound t rp small dp big hi (show 0 < y+shift w from Nat.add_pos_left yp _)
      (fit w hw) (fun e => good ⟨w,hw,e⟩)
  refine (up_rows b hl r y).trans ((sum_le_sum bound).trans ?_)
  simp only [Nat.sub_add_eq]
  rw [← sum_mul,sum_add_distrib,sum_scale,tuples_size]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  have c : (∑ w ∈ tuples H r, weight B H (x-shift w))/δ ≤ (H:ℝ)^r * δ :=
    (div_le_iff₀ dp).mpr (by rw [mul_assoc,← sq];exact cost)
  rw [pow_succ]
  have e : (L:ℝ) ≤ 2*H := by exact_mod_cast hi
  have a : (H:ℝ)^r*(5*δ)+(∑ w ∈ tuples H r, weight B H (x-shift w))/δ ≤
      6*δ*(H:ℝ)^r := by linarith only [c]
  exact ((mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) L)).trans
    (mul_le_mul_of_nonneg_left e (by positivity))).trans_eq (by ring)

#print axioms plus_hits
end
end Screen
