import BudgetGrowStep
import BufferMirror

/-! At the bottom edge a shift subtracting too much must use the
largest digit. The same r/h loss as in the insertion bound suffices. -/
namespace Budget.Grow
open Finset BinaryLayer Spread BudgetStatement PowerStatement
open scoped Classical
noncomputable section
variable {P : Finset ℕ} {h r n : ℕ} {a b y : ℝ}

lemma legal_bound (hp : 0 < h) (rh : r < h) (odd : Odd n) (ht : H n = h)
    (lower : b ≤ score P n h r) :
    (h:ℝ) * (b * h.choose r) ≤ legalScore P r n * (h.choose r * (h:ℝ)) +
      r * (h.choose r:ℝ) := by
  let A := viable h r n
  let F := (layer h r).filter (safe P n)
  let G := A.filter (safe P n)
  have inc : A ⊆ layer h r := filter_subset ..
  have allSets : F ⊆ G ∪ (layer h r \ A) := by
    intro s hs
    obtain ⟨m,ok⟩ := mem_filter.mp hs
    by_cases v : s ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨v,ok⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,v⟩)
  have loss : size F ≤ size G + ((h.choose r:ℝ) - size A) := by
    have u := (card_le_card allSets).trans (card_union_le ..)
    have e := Nat.cast_le (α:=ℝ) |>.mpr u
    rwa [Nat.cast_add,card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc),layer_card] at e
  have lo : 2^h ≤ n := ht ▸ Nat.pow_log_le_self 2 odd.pos.ne'
  have room := floor_count (k:=r) hp lo
  have den : 0 < size A := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (Nat.choose_pos rh.le) (Nat.sub_pos_of_lt rh)).trans_le room))
  have cap : size A ≤ (h.choose r:ℝ) := by
    exact size_mono inc |>.trans_eq (by rw [size,layer_card])
  have count : size G = legalScore P r n * size A := by
    rw [legalScore,Buffer.possible odd,ht]
    exact (div_mul_cancel₀ _ den.ne').symm
  have initial : b * (h.choose r:ℝ) ≤ size F :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos rh.le) : 0 < (h.choose r:ℝ))).mp lower
  have safeCount := mul_le_mul_of_nonneg_left cap
    (by unfold legalScore;positivity : 0 ≤ legalScore P r n)
  have floor : (h.choose r:ℝ) * ((h:ℝ)-r) ≤ size A*h := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr room
    rwa [Nat.cast_mul,Nat.cast_sub rh.le,Nat.cast_mul] at e
  rw [count] at loss
  linarith only [mul_le_mul_of_nonneg_left (initial.trans loss) (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_left safeCount (Nat.cast_nonneg h),floor]

lemma pay (rh : r < h) (enough : (r:ℝ) ≤ (b-a)*h)
    (loss : (h:ℝ) * (b * h.choose r) ≤ y * (h.choose r * (h:ℝ)) +
      r * (h.choose r:ℝ)) : a ≤ y := by
  have pos : 0 < (h.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rh.le)
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le r).trans_lt rh)
  apply le_of_mul_le_mul_right _ (mul_pos pos hp)
  linarith only [loss,mul_le_mul_of_nonneg_right enough pos.le]

#print axioms legal_bound
#print axioms pay

end
end Budget.Grow
