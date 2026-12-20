import SurviveProduct

/-! Count the exceptional primes by period, avoiding an assumption on their
number up to the much larger threshold 2^(2^u). -/
namespace ShiftGap.Envelope
open Finset Real Orders Rankin Filter
open scoped Classical
noncomputable section

def special (u : ℕ) : Finset ℕ :=
  (Ioc 0 (2^(2^u))).filter (fun q => Allowed q ∧ W q ∧ period q ≤ 2^u)

def sparse : Prop := ∃ r : ℕ, 1 ≤ r ∧
  ∀ᶠ u : ℕ in atTop, (special u).card * r ≤ (r-1)*u

variable {s : Finset ℕ} {u q B : ℕ}

lemma mod_bound (pr : Allowed q) : q < 2^period q := by
  have pp : 0 < period q := (finOrder pr).orderOf_pos
  have big := one_lt_pow₀ (by decide : 1 < (2:ℕ)) pp.ne'
  have d : q ∣ 2^period q - 1 :=
    (Nat.modEq_iff_dvd' big.le).mp (ord_iff.mp divides).symm
  have := Nat.le_of_dvd (by omega : 0 < 2^period q - 1) d
  omega

lemma special_mem : q ∈ special u ↔ Allowed q ∧ W q ∧ period q ≤ 2^u := by
  rw [special,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_Ioc.mpr ⟨h.1.1.pos,(mod_bound h.1).le.trans (Nat.pow_le_pow_right (by decide) h.2.2)⟩

def specialCost (u : ℕ) : ℝ := 2*((u:ℝ)+2)/2^u

lemma special_step (u : ℕ) :
    ((u:ℝ)+1)/2^u + specialCost (u+1) = specialCost u := by
  unfold specialCost
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma special_layer (size : (special (u+1)).card ≤ u+1)
    (h : ∀ q ∈ s, Allowed q ∧ W q ∧ 2^u < period q ∧ period q ≤ 2^(u+1)) :
    ∑ q ∈ s, density q ≤ ((u:ℝ)+1)/2^u := by
  have sub : s ⊆ special (u+1) := fun q hq => special_mem.mpr
    ⟨(h q hq).1,(h q hq).2.1,(h q hq).2.2.2⟩
  calc
    _ ≤ ∑ _q ∈ s, (1:ℝ)/2^u := sum_le_sum (fun q hq => by
      rw [density]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (h q hq).2.2.1.le))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans size)
        (by positivity)

lemma special_span (size : ∀ j ≥ B, (special j).card ≤ j) (low : B ≤ u) (k : ℕ)
    (h : ∀ q ∈ s, Allowed q ∧ W q ∧ 2^u < period q ∧ period q ≤ 2^(u+k)) :
    ∑ q ∈ s, density q ≤ specialCost u := by
  induction k generalizing u s with
  | zero =>
    have emp : s = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      not_lt_of_ge (h q hq).2.2.2 (h q hq).2.2.1
    rw [emp,sum_empty,specialCost];positivity
  | succ k ih =>
    rw [← sum_filter_add_sum_filter_not s (fun q => period q ≤ 2^(u+1)),← special_step]
    apply add_le_add
    · apply special_layer (size _ (by omega))
      intro q hq
      obtain ⟨mem,hi⟩ := mem_filter.mp hq
      exact ⟨(h q mem).1,(h q mem).2.1,(h q mem).2.2.1,hi⟩
    apply ih (by omega : B ≤ u+1)
    intro q hq
    obtain ⟨mem,hi⟩ := mem_filter.mp hq
    obtain ⟨pr,w,_,up⟩ := h q mem
    rw [show u+1+k = u+k.succ by omega]
    exact ⟨pr,w,lt_of_not_ge hi,up⟩

theorem special_tail (size : ∀ j ≥ B, (special j).card ≤ j) (low : B ≤ u)
    (h : ∀ q ∈ s, Allowed q ∧ W q ∧ q ∉ special u) :
    ∑ q ∈ s, density q ≤ specialCost u := by
  let k := ∑ q ∈ s, period q
  apply special_span size low k
  intro q hq
  obtain ⟨pr,w,out⟩ := h q hq
  have le : period q ≤ k := single_le_sum (f:=period) (fun _ _ => Nat.zero_le _) hq
  refine ⟨pr,w,lt_of_not_ge (fun t => out (special_mem.mpr ⟨pr,w,t⟩)),?_⟩
  exact (le.trans (Nat.le_add_left k u)).trans Nat.lt_two_pow_self.le

end
end ShiftGap.Envelope
