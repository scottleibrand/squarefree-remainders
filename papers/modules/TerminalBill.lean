import TerminalRows

/-! An exceptional row is charged its whole possible size. Bound the
sum of charges using incidence with all viable k-sets. -/
namespace Terminal
open Finset Filter BinaryLayer Spread Representation TerminalStatement
open scoped Classical
noncomputable section
variable {B T j m h L y r k n : ℕ} {δ : ℝ} {s : Finset ℕ}

def contribution (B T h j n : ℕ) (s : Finset ℕ) : ℝ :=
  model B T j (opposite B (n-value s)) * weight h j s

lemma bounded (cy : cycle B T) (h j n : ℕ) (s : Finset ℕ) :
    0 ≤ contribution B T h j n s ∧ contribution B T h j n s ≤ weight h j s :=
  ⟨mul_nonneg (model_range cy.1 ..).1 (weight_nn ..),
    mul_le_of_le_one_left (weight_nn ..) (model_range cy.1 ..).2⟩

lemma per_group (cy : cycle B T) (dp : 0 < δ) (eq : h = k+(m+1)+2)
    (odd : Odd n) (up : n < 2^(h+1)) (ok : controlled B T h m δ)
    (xs : s ∈ ends h n) :
    |size (part h (good h k n) s) - contribution B T h (m+1) n s| ≤
      (30*δ+flag (PlusRow.marked B δ h m n s))*((k+(m+1)).choose (m+1):ℝ) := by
  rw [active,show h-2=k+(m+1) by omega] at xs
  obtain ⟨a,lt⟩ := mem_filter.mp xs
  by_cases bad : PlusRow.marked B δ h m n s
  · rw [yes bad]
    have z := cap (F:=good h k n) ((filter_subset ..).trans (filter_subset ..)) a
    have c := cap (F:=viable h k n) (filter_subset ..) a
    rw [ways xs] at c
    obtain ⟨lo,hi⟩ := bounded cy h (m+1) n s
    refine le_trans (b:=((k+(m+1)).choose (m+1):ℝ)) ?_
      (le_mul_of_one_le_left (by positivity) (by linarith))
    rw [abs_le]
    constructor <;> linarith only [z,c,lo,hi,size_nonneg (part h (good h k n) s)]
  rw [no bad,add_zero,successes xs]
  exact ok k eq _ (run_le h s) _ (Nat.Odd.sub_even lt.le odd (even_value s (layer_mem.mp a).1))
    ((Nat.sub_le ..).trans up.le) (fun w => bad ⟨lt,w⟩)

lemma charge (cy : cycle B T) (dp : 0 < δ) (eq : h = k+(m+1)+2)
    (odd : Odd n) (ht : Nat.log 2 n = h) (ok : controlled B T h m δ)
    (few : ¬PlusRow.rare B δ δ m n) :
    |(∑ s ∈ ends h n, size (part h (good h k n) s)) -
      ∑ s ∈ ends h n, contribution B T h (m+1) n s| ≤
      31*δ*(((m+1)+2).choose (m+1):ℝ)*size (viable h k n) := by
  have up := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  rw [ht] at up
  have small : PlusRow.bill B δ h m n (h-2) ≤ δ*size (ends h n) := by
    by_contra! bad
    apply few
    rw [PlusRow.rare,ht]
    exact ⟨h-2,ht,by omega,bad⟩
  have pay : (∑ s ∈ ends h n, flag (PlusRow.marked B δ h m n s)) ≤ δ*size (ends h n) := by
    rw [flag_sum,active]
    exact (size_mono (filter_subset_filter _ (filter_subset ..))).trans small
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ xs =>
    per_group cy dp eq odd up ok xs)).trans ?_)
  rw [← sum_mul,sum_add_distrib,sum_scale]
  let Z : ℝ := (k+(m+1)).choose (m+1)
  have zp : 0 ≤ Z := Nat.cast_nonneg _
  have t := mul_le_mul_of_nonneg_right (add_le_add_right pay (size (ends h n)*(30*δ))) zp
  refine t.trans ?_
  have g := mul_le_mul_of_nonneg_left (aggregate eq n) (by positivity : 0 ≤ 31*δ)
  unfold Z
  linarith only [g]

#print axioms charge
end
end Terminal
