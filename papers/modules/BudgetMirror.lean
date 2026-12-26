import BudgetMirrorCut
import BufferMirror

/-! A lower bound on every affordable full layer transfers to the
upper edge. The smaller budget exponent ensures that the original
hypothesis applies even on shorter intervals of exponents. -/
namespace Budget
open Finset Filter BinaryLayer BudgetStatement PowerStatement JointStatement
open RosterStatement (weight)
open ShiftGap.Envelope (Good)
open Mirror
open scoped Classical
noncomputable section

namespace Mirror

lemma slack (r : ℕ) {a b : ℝ} (lt : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a ≤ b - |b| * δ * scale r := by
  have pos : 0 < |b| * scale r + 1 := by unfold scale;positivity
  obtain ⟨δ,dp,small⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ) < 1) (div_pos (sub_pos.mpr lt) pos))
  obtain ⟨ds,e⟩ := lt_min_iff.mp small
  exact ⟨δ,dp,ds,by linarith only [dp,(lt_div_iff₀ pos).mp e]⟩

lemma shorter {r : ℕ} {b δ : ℝ} (fb : floorAt r b) (dp : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop, ∀ P, Good P →
      weight P ≤ ((2:ℝ)^h)^γ → ∀ L : ℕ, δ*h ≤ (L:ℝ) → ∀ x, b ≤ score P x L r := by
  obtain ⟨g,gp,ev⟩ := fb
  obtain ⟨N,ok⟩ := eventually_atTop.mp ev
  obtain ⟨J,large⟩ := exists_nat_gt ((N:ℝ)/δ)
  refine ⟨δ*g,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop J] with h hj
  intro P pr low L long
  have fit : N ≤ L := by
    have high := (div_lt_iff₀ dp).mp (large.trans_le (Nat.cast_le.mpr hj))
    rw [mul_comm] at high
    exact Nat.cast_le.mp (high.le.trans long)
  apply ok L fit P pr
  apply low.trans
  rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_assoc,mul_comm (h:ℝ)]
  exact mul_le_mul_of_nonneg_right long gp.le

lemma legal {h n k r : ℕ} {a b δ : ℝ} {P : Finset ℕ}
    (odd : Odd n) (ht : H n = h) (eq : h = k+r+1) (half : h ≤ 2*k)
    (pr : Good P) (dp : 0 < δ) (rp : 1 ≤ r) (loss : a ≤ b - |b| * δ * scale r)
    (far : separated h n (cut δ h))
    (ok : ∀ L : ℕ, δ*h ≤ (L:ℝ) → ∀ x, b ≤ score P x L r) :
    a ≤ legalScore P k n := by
  have lo : 2^h ≤ n := ht ▸ Nat.pow_log_le_self 2 odd.pos.ne'
  have pos : 0 < Spread.size (viable h k n) := by
    apply Nat.cast_pos.mpr
    exact Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.choose_pos (by omega : k ≤ h))
      (show 0 < h-k by omega)).trans_le (floor_count (by omega) lo))
  rw [legalScore,Buffer.possible odd,ht]
  apply (le_div_iff₀ pos).mpr
  exact (mul_le_mul_of_nonneg_right loss pos.le).trans
    (aggregate pr dp rp eq half lo (cut_le dp h) (cut_tail δ h) far ok)

end Mirror

theorem reflected {r : ℕ} {a b : ℝ} (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) :
    ∃ γ : ℝ, 0 < γ ∧ ExceptionQuestion.saving (Probe.total (fun n =>
      Odd n ∧ 2*r+1 ≤ H n ∧ ∃ P, Good P ∧ weight P ≤ ((2:ℝ)^(H n))^γ ∧
        legalScore P (H n-(r+1)) n < a)) := by
  obtain ⟨δ,dp,ds,loss⟩ := slack r lt
  obtain ⟨γ,gp,ev⟩ := shorter fb dp
  refine ⟨γ,gp,save dp ds ?_⟩
  filter_upwards [ev,eventually_ge_atTop (2*r+2)] with h ok high
  rintro n mem ⟨odd,_,P,pr,low,bad⟩ far
  have ht := height mem odd
  rw [ht] at low
  exact bad.not_ge (legal odd ht (by omega) (by omega) pr dp rp loss far (ok P pr low))

#print axioms reflected

end
end Budget
