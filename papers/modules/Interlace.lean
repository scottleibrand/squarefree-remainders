import ZeroConclusion

/-! A failure with no size threshold persists at every threshold.
The last slices force the largest omission and raise that baseline
to the failure frequency for one fewer power. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread
open DyadicLaw (avg)
open ZeroStatement (earlyModel lateModel loss)
open scoped Classical
noncomputable section

variable {B T r : ℕ} {a b c d : ℝ}

lemma floor_frequency (B L k j : ℕ) : bottom B k ≤ frequency B L k j := by
  rw [frequency,bottom,avg,avg]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases h : possible B k x
  · rw [silent,no (not_not.mpr h)]
    exact nn _
  have fail : ¬∃ s ∈ page B L k x, j < value s := fun ⟨_,m,_⟩ => h (possible_of m)
  rw [upper,yes fail]
  exact flag_le_one _

lemma finite_interlace (cy : cycle B T) (r : ℕ) :
    earlyModel B T (r+1) + (earlyModel B T r - earlyModel B T (r+1)) / 2^(r+1)
      ≤ lateModel B T r := by
  let L := (r+1)*T
  let D := L-(r+1)
  let K := 2^L-2^D
  let g := frequency B L (r+1)
  let c := bottom B (r+1)
  have j : r+1 ≤ L := Nat.le_mul_of_pos_right _ cy.1
  have eq : K+2^D = 2^L := Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have p : 0 < ((2^L:ℕ):ℝ) := by positivity
  rw [early_eq cy,early_eq cy,late_eq]
  change c + (bottom B r-c) / _ ≤ avg (2^L) g
  rw [avg,← le_sub_iff_add_le',div_sub' p.ne']
  have sub : Ico K (2^L) ⊆ range (2^L) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have nnG (b : ℕ) (_ : b ∈ range (2^L)) (_ : b ∉ Ico K (2^L)) : 0 ≤ g b - c :=
    sub_nonneg.mpr (floor_frequency ..)
  have slices : ∑ _ ∈ Ico K (2^L), (bottom B r-c) ≤ ∑ b ∈ range (2^L), (g b-c) :=
    (sum_le_sum (fun b hb => sub_le_sub_right ((cap cy (show L = (r+1)*T from rfl)
      (mem_Ico.mp hb).2).2 (mem_Ico.mp hb).1) c)).trans
        (sum_le_sum_of_subset_of_nonneg sub nnG)
  have co : 2^L-K=2^D := by rw [← eq,Nat.add_sub_cancel_left]
  rw [sum_scale,size,Nat.card_Ico,co,Nat.cast_pow,Nat.cast_ofNat,sum_sub_distrib,sum_scale,size,
    card_range] at slices
  rw [le_div_iff₀ p]
  refine le_trans (le_of_eq ?_) slices
  have e : L=D+(r+1) := (Nat.sub_add_cancel j).symm
  rw [Nat.cast_pow,Nat.cast_ofNat,e,pow_add _ D]
  field_simp

theorem interlace (s : bracketed r a b) (t : bracketed (r+1) c d) :
    c + (a-c) / 2^(r+1) ≤ b := by
  refine le_of_forall_pos_le_add (fun ε ep => ?_)
  obtain ⟨B,l,u⟩ := (small ep).exists
  have cy := common_cycle B
  have sm := s B _ l cy
  have tm := t B _ l cy
  have p : (0:ℝ) < 2^(r+1) := by positivity
  have m : 0 ≤ (2:ℝ)^(r+1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have j := mul_le_mul_of_nonneg_right tm.2.1 m
  have k := mul_le_mul_of_nonneg_right u.le p.le
  have finite := (finite_interlace cy r).trans sm.2.2.1
  rw [add_div' _ _ _ p.ne',div_le_iff₀ p] at finite ⊢
  linarith only [finite,sm.2.1,j,k]

#print axioms finite_interlace
#print axioms interlace

end
end NoHit
