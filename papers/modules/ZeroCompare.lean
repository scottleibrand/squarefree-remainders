import ZeroCrown

/-! Forcing the largest omitted digit projects onto the early model. The final binary subinterval makes this choice compulsory. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open ZeroStatement (earlyModel lateModel)
variable {d L b : ℕ}

lemma translation (B L r : ℕ) :
    ∑ x ∈ range (modulus B), silent B r (remove B L x) =
      ∑ x ∈ range (modulus B), silent B r x := by
  apply DyadicEdge.permute (u:=remove B L) (modulus_pos _)
  · intro i hi j hj eq
    exact (Nat.ModEq.add_right_cancel' _ eq).eq_of_lt_of_lt hi hj
  intro i _
  rw [silent,silent,poss_eq r (Nat.mod_modEq _ _)]

lemma cap (cy : cycle B T) (fit : L = (r+1)*T) (lt : b < 2^L) :
    frequency B L (r+1) b ≤ bottom B r ∧
    (2^L-2^(L-(r+1)) ≤ b → bottom B r ≤ frequency B L (r+1) b) := by
  rw [frequency,bottom,avg,avg,← translation B L r]
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity),
    fun high => div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)⟩
  · intro x _
    by_cases c : possible B r (remove B L x)
    · obtain ⟨s,m,e,_⟩ := (using_top cy fit lt).mpr c
      have hit : ∃ s ∈ page B L (r+1) x, b < value s := ⟨s,m,e⟩
      rw [upper,no (not_not.mpr hit)]
      exact nn _
    rw [silent,yes c]
    exact flag_le_one _
  intro x _
  by_cases hit : ∃ s ∈ page B L (r+1) x, b < value s
  · obtain ⟨s,m,e⟩ := hit
    have c := (using_top cy fit lt).mp ⟨s,m,e,must (mem_filter.mp m).1 high e⟩
    rw [silent,no (not_not.mpr c)]
    exact nn _
  rw [upper,yes hit]
  exact flag_le_one _

lemma compare (cy : cycle B T) (r : ℕ) :
    earlyModel B T r / 2^(r+1) ≤ lateModel B T r ∧ lateModel B T r ≤ earlyModel B T r := by
  let L := (r+1)*T
  let D := L-(r+1)
  let K := 2^L-2^D
  let g := frequency B L (r+1)
  have j : r+1 ≤ L := Nat.le_mul_of_pos_right _ cy.1
  have d : 2^D ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have eq : K+2^D = 2^L := Nat.sub_add_cancel d
  have p : 0 < ((2^L:ℕ):ℝ) := by positivity
  rw [early_eq cy,late_eq]
  change bottom B r / _ ≤ avg (2^L) g ∧ avg (2^L) g ≤ _
  rw [avg,le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have sub : Ico K (2^L) ⊆ range (2^L) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
    have nnG (b : ℕ) (_ : b ∈ range (2^L)) (_ : b ∉ Ico K (2^L)) : 0 ≤ g b :=
      div_nonneg (sum_nonneg (fun _ _ => nn _)) (Nat.cast_nonneg _)
    refine le_trans (b:=∑ _ ∈ Ico K (2^L), bottom B r) (le_of_eq ?_)
      ((sum_le_sum (fun b hb => (cap cy (show L = (r+1)*T from rfl)
        (mem_Ico.mp hb).2).2 (mem_Ico.mp hb).1)).trans
        (sum_le_sum_of_subset_of_nonneg sub nnG))
    have e : L=D+(r+1) := (Nat.sub_add_cancel j).symm
    have co : 2^L-K=2^D := by rw [← eq,Nat.add_sub_cancel_left]
    rw [sum_scale,size,Nat.card_Ico,co,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    rw [e,pow_add _ D]
    field_simp
  refine (sum_le_sum (fun b hb => (cap cy (show L = (r+1)*T from rfl)
    (mem_range.mp hb)).1)).trans_eq ?_
  rw [sum_scale,size,card_range,mul_comm]

#print axioms compare

end
end NoHit
