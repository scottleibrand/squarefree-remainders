import PlusSum
import RepresentationWindow

namespace PlusRow
open Finset Spread Representation Real Filter
open scoped Classical
noncomputable section
variable {H m r B L R y T : ℕ} {δ : ℝ}

theorem losses (t : Tail r B δ) (many : r ≤ m) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (big : 2^(2*R) ≤ H) (cap : m+2 ≤ H)
    (odd : Odd y) (le : y ≤ 2^(H+1)) (good : ¬unusual B δ H m y) :
    let x := pad B (height H m) - y
    0 ≤ total H (m+1) (safe B x) - total H (m+1) (win y) ∧
    total H (m+1) (safe B x) - total H (m+1) (win y) ≤ 12*δ*(H:ℝ)^(m+1) := by
  let L := height H m
  have hl : H ≤ L := Nat.le_add_right ..
  have hi : L ≤ 2*H := by unfold L height;omega
  have yl := wide H m le
  have small_y : y ≤ pad B L := (Nat.le_add_right ..).trans (yl.le.trans (pad_ge B L))
  have fit (w) (h : w ∈ tuples H m) : y+shift w < 2^L :=
    (Nat.add_le_add_left (size_shift h).1 _).trans_lt yl
  have legal (w) (h : w ∈ tuples H m) : shift w ≤ pad B L-y := by
    have := (fit w h).le.trans (pad_ge B L)
    omega
  have cost := total_weight t many legal
  let x := pad B L-y
  constructor
  · apply sub_nonneg.mpr
    apply sum_le_sum
    intro w _
    by_cases ok : win y w
    · rw [yes ok,yes (win_small small_y ok)]
    rw [no ok]
    exact nn _
  have bound (w) (hw : w ∈ tuples H m) :=
    tally_bound t rp small dp big hi (show 0 < y+shift w from Nat.add_pos_left odd.pos _)
      (fit w hw) (fun e => good ⟨w,hw,e⟩)
  change total H (m+1) (safe B x) - total H (m+1) (win y) ≤ _
  rw [total,total,← sum_sub_distrib,tuples_sum,sum_comm]
  refine (sum_le_sum fun w hw => (gap odd small_y hl hw).trans (bound w hw)).trans ?_
  simp only [Nat.sub_add_eq]
  rw [← sum_mul,sum_add_distrib,sum_scale,tuples_size]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  have c : (∑ w ∈ tuples H m, weight B H (x-shift w))/δ ≤ (H:ℝ)^m * δ :=
    (div_le_iff₀ dp).mpr (by rw [mul_assoc,← sq];exact cost)
  rw [pow_succ]
  have e : (L:ℝ) ≤ 2*H := by exact_mod_cast hi
  have a : (H:ℝ)^m*(5*δ)+(∑ w ∈ tuples H m, weight B H (x-shift w))/δ ≤
      6*δ*(H:ℝ)^m := by linarith only [c]
  exact ((mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) L)).trans
    (mul_le_mul_of_nonneg_left e (by positivity))).trans_eq (by ring)

lemma periods (cy : cycle B T) (dp : 0 < δ) (m : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ x : ℕ, |total H (m+1) (safe B x) -
      model B T (m+1) x*(H:ℝ)^(m+1)| ≤ δ*(H:ℝ)^(m+1) := by
  filter_upwards [eventually_ready cy.1 dp m 0] with H ok
  intro x
  let L := cutLength m T H
  have hp : 0 < H := (Nat.succ_pos _).trans_le ok.high
  have le : L ≤ H := cut_small ..
  obtain ⟨a,b⟩ := total_gap le (m+1) (safe B x)
  rw [full_cycle cy (show T ∣ L from dvd_mul_right ..)] at a b
  have diff : 0 ≤ (H:ℝ)^(m+1)-(L:ℝ)^(m+1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _)
  obtain ⟨p,u⟩ := model_range cy.1 B (m+1) x
  have c : (H:ℝ)^(m+1)-(L:ℝ)^(m+1) ≤ δ*(H:ℝ)^(m+1) := cutoff_cost hp ok.trim
  rw [abs_le]
  constructor <;> linarith only [a,b,c,mul_nonneg p diff,mul_le_of_le_one_left diff u]

#print axioms losses
#print axioms periods
end
end PlusRow
