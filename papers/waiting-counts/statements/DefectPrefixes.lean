import DefectNeed

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
open ShiftGap
variable {X η κ C a γ : ℝ} {L H i : ℕ}

def shortfall (X κ a : ℝ) (n : ℕ) :=
  Odd n ∧ (n:ℝ) ≤ X ∧ ∃ L : ℕ, 2^L < n ∧ κ*log X ≤ L ∧
    ((successes n L).card:ℝ) ≤ a*L

lemma height_le (nx : (n:ℝ) ≤ X) (lh : 2^L < n) : L ≤ ⌊(1/log 2)*log X⌋₊ := by
  have p := Nat.cast_le (α:=ℝ) |>.mpr lh.le
  rw [Nat.cast_pow,Nat.cast_ofNat] at p
  have l := log_le_log (by positivity) (p.trans nx)
  rw [log_pow] at l
  apply Nat.le_floor
  rw [one_div,inv_mul_eq_div]
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr l

theorem prefixes (v : SquareCap) (ep : 0 < η) (eu : η ≤ 1/2)
    (low : a < Envelope.θ) (room : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, ∀ B R : ℕ, 0 < R → (R:ℝ) ≤ X →
      (((Ioc B (B+R)).filter (shortfall X κ a)).card:ℝ) ≤ √R * X^(3*η) := by
  obtain ⟨τ,tp,t⟩ := required v ep low room
  obtain ⟨N,h⟩ := eventually_atTop.mp t
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [count ep eu tp (by positivity : (0:ℝ)<1/log 2),eventually_ge_atTop 1,
    (tendsto_log_atTop.const_mul_atTop room).eventually (eventually_ge_atTop (N:ℝ))]
    with X bound xp big
  intro B R rp ru
  let K := (1/log 2)*log X
  have hl : (0:ℝ) ≤ K := mul_nonneg (by positivity) (log_nonneg xp)
  have hc : ((powers ⌊K⌋₊).card:ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_image_le.trans_eq (card_range _))).trans (Nat.floor_le hl)
  apply le_trans _ (bound _ B R rp ru hc)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨win,odd,nx,L,legal,len,few⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨win,h L (Nat.cast_le.mp (le_trans big len)) n _ X odd nx
    (height_le nx legal) legal len few⟩

#print axioms prefixes
end
end Defect
