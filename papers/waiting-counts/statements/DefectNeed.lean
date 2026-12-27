import DefectLoss

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
open ShiftGap
variable {X η κ C a γ : ℝ} {L H i : ℕ}

lemma few_deep (v : SquareCap) (ep : 0 < η) :
    ∃ D : ℕ, ∀ (n L H : ℕ) (X : ℝ), Odd n → (n:ℝ) ≤ X → L ≤ H → 2^L < n →
      Envelope.count (small X η H n) n L ≤ (successes n L).card + D := by
  obtain ⟨D,h⟩ := v ep
  refine ⟨D,?_⟩
  intro n L H X odd nx lh fit
  let T := Envelope.left (small X η H n) n L
  let F := T \ successes n L
  have z : (F.image (fun i => 1+i)).card ≤ D := by
    apply h _ _ odd
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact (loss_each odd nx ep lh fit a).resolve_left b
  rw [card_image_of_injective _ (fun i j e => Nat.add_left_cancel e)] at z
  have sub : T ⊆ successes n L ∪ F := by
    intro i hi
    by_cases b : i ∈ successes n L
    · exact mem_union_left _ b
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,b⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left z _))

theorem required (v : SquareCap) (ep : 0 < η) (low : a < Envelope.θ)
    (room : 0 < κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ L : ℕ in atTop, ∀ (n H : ℕ) (X : ℝ), Odd n →
      (n:ℝ) ≤ X → L ≤ H → 2^L < n → κ*log X ≤ L →
      ((successes n L).card:ℝ) ≤ a*L → crowd X η τ (powers H) n := by
  obtain ⟨b,ab,bt⟩ := exists_between low
  have pos := sub_pos.mpr ab
  obtain ⟨D,h⟩ := few_deep v ep
  refine ⟨(b-a)/2*κ,by positivity,?_⟩
  filter_upwards [Envelope.uniform bt,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((D:ℝ)/((b-a)/2)))] with L bound large
  intro n H X odd nx lh fit big f
  have p := bound _ (good X η H n) n
  have q := Nat.cast_le (α:=ℝ) |>.mpr (h n L H X odd nx lh fit)
  rw [Nat.cast_add] at q
  have l := (div_le_iff₀ (by positivity : 0 < (b-a)/2)).mp large
  have r := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (b-a)/2)
  unfold crowd
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card
    (show small X η H n ⊆ eligible (pool X η) (powers H) n from filter_subset ..)))
  linarith only [p,q,l,r,f]

#print axioms required
end
end Defect
