import LayerAbsolute

/-! On a full dyadic interval positivity leaves at least the fraction of
sets omitting the largest digit. The absolute error is now relative to
the number of viable choices, uniformly in the cutoff. -/
namespace BinaryLayer
open Finset Real
noncomputable section
variable {a b d H k n K : ℕ} {η : ℝ}

lemma floor_count (hp : 0 < H) (low : 2^H ≤ n) :
    H.choose k * (H-k) ≤ (viable H k n).card * H := by
  cases H with
  | zero => omega
  | succ h =>
    have sub : layer h k ⊆ viable (h+1) k n := by
      intro s hs
      obtain ⟨inc,len⟩ := layer_mem.mp hs
      exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
        (small_value inc).trans_le low⟩
    rw [← Nat.choose_mul_succ_eq,← layer_card]
    exact Nat.mul_le_mul_right _ (card_le_card sub)

lemma interior_bounds (ap : 0 < a) (h : interior a b H k) :
    H ≤ a*k ∧ k ≤ H ∧ H ≤ a*(H-k) := by
  obtain ⟨l,r⟩ := h
  rw [add_mul,one_mul] at l r
  have kh : k ≤ H :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_left ..).trans r) ap
  rw [Nat.mul_sub]
  exact ⟨by omega,kh,by omega⟩

lemma plenty (hp : 0 < H) (low : 2^H ≤ n) {c : ℕ} (room : H ≤ c*(H-k)) :
    H.choose k ≤ c*(viable H k n).card := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ H.choose k * (c*(H-k)) := Nat.mul_le_mul_left _ room
    _ = c*(H.choose k*(H-k)) := by ring
    _ ≤ c*((viable H k n).card*H) := Nat.mul_le_mul_left _ (floor_count hp low)
    _ = _ := by ring

lemma to_relative (ep : 0 < η) {c : ℕ} (cp : 0 < c) (kh : k ≤ H)
    (floor : H.choose k ≤ c*(viable H k n).card)
    (estimate : |((good H k n).card:ℝ) - (viable H k n).card * (8/π^2)| ≤
      (η/c)*H.choose k) :
    0 < (viable H k n).card ∧
    |((good H k n).card:ℝ)/(viable H k n).card - 8/π^2| ≤ η := by
  have pos := (Nat.choose_pos kh).trans_le floor
  have vp : 0 < (viable H k n).card := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
  have vr : 0 < ((viable H k n).card:ℝ) := by positivity
  refine ⟨vp,?_⟩
  rw [div_sub' vr.ne',abs_div,abs_of_pos vr,div_le_iff₀ vr]
  refine estimate.trans ((mul_le_mul_of_nonneg_left
    (show (H.choose k:ℝ) ≤ c*(viable H k n).card by exact_mod_cast floor)
    (by positivity : 0 ≤ η/c)).trans_eq ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem pointwise (blk : Block a b d) (ep : 0 < η) :
    ∃ J : ℕ, 0 < J ∧ ∀ H k n : ℕ, J ≤ H → interior a b H k →
      Odd n → 2^H ≤ n → n < 2^(H+1) →
      0 < (viable H k n).card ∧
      |((good H k n).card:ℝ)/(viable H k n).card - 8/π^2| ≤ η := by
  have ap := blk.width
  obtain ⟨K,kp,est⟩ := all_translates blk (show 0 < η/a by positivity)
  refine ⟨a*K,Nat.mul_pos ap kp,?_⟩
  intro H k n big inside odd low small
  obtain ⟨l,kh,h⟩ := interior_bounds ap inside
  have u := Nat.le_of_mul_le_mul_left (big.trans l) ap
  have v := Nat.le_of_mul_le_mul_left (big.trans h) ap
  exact to_relative ep ap kh (plenty ((Nat.mul_pos ap kp).trans_le big) low h)
    (est H k n inside u (by omega) odd small)

theorem eighths (ep : 0 < η) :
    ∃ J : ℕ, 0 < J ∧ ∀ H k n : ℕ, J ≤ H → H ≤ 8*k → 8*k ≤ 7*H →
      Odd n → 2^H ≤ n → n < 2^(H+1) →
      0 < (viable H k n).card ∧
      |((good H k n).card:ℝ)/(viable H k n).card - 8/π^2| ≤ η := by
  obtain ⟨J,p,h⟩ := pointwise example_block ep
  exact ⟨J,p,fun H k n big _ _ => h H k n big (by unfold interior;constructor <;> omega)⟩

#print axioms pointwise
#print axioms eighths
end
end BinaryLayer
