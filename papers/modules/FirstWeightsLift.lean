import FirstWeightsSelect

/-! A fixed finite model controls whole blocks uniformly in the waiting
time t once the t powers fit. The same discrepancy estimate then passes
to fixed binary cells. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}

open Stopping (discrepancy)
open DyadicEdge (box)
open ZeroStatement (loss)

lemma discrepancy_eq (B t h : ℕ) :
    discrepancy (waiting t) (fun h i => test B t (input h i)) h =
      block h (waiting t) - block h (test B t) := by
  rw [discrepancy,box,block,block,← sub_div,← sum_sub_distrib]
  exact congrArg (fun x : ℝ => x / (2:ℝ)^h) (sum_congr rfl
    (fun _ _ => abs_of_nonneg (sub_nonneg.mpr (low ..))))

lemma close (lb : 2 ≤ B) (ep : 0 < ε) (t : ℕ) :
    ∀ᶠ h in atTop, discrepancy (waiting t) (fun h i => test B t (input h i)) h ≤
      loss B + ε := by
  obtain ⟨f,ok⟩ := select B t
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨C,le,p⟩ := ((eventually_ge_atTop B).and
    ((lim.const_div_atTop (4*modulus B)).eventually (gt_mem_nhds (half_pos ep)))).exists
  filter_upwards [NoHit.powDecay (modulus C) (half_pos ep),eventually_ge_atTop t] with h e ge
  have miss := NoHit.selection B C h lb le f
  have err (i : ℕ) (hi : i ∈ range (2^h)) :
      |waiting t (input h i) - test B t (input h i)| ≤ flag (ZeroStatement.miss B f (input h i)) := by
    have a := DyadicEdge.bounds (mem_range.mp hi)
    have l : 2^t < input h i :=
      (Nat.pow_lt_pow_right (by decide) (show t < h+1 by omega)).trans_le a.1
    rw [abs_of_nonneg (sub_nonneg.mpr (low ..))]
    exact sub_le_iff_le_add'.mpr (ok _ l a.2.2)
  rw [NoHit.same,NoHit.same] at miss
  exact (div_le_div_of_nonneg_right (sum_le_sum err) (by positivity :
    (0:ℝ) ≤ 2^h)).trans (miss.trans (by linarith only [p,e]))

lemma predict_eq (B t : ℕ) : prediction B t = avg (modulus B) (test B t) := by
  rw [prediction,NoHit.same]
  rfl

lemma test_eq (B t x : ℕ) : test B t x = test B t (x%modulus B) := by
  rw [test,test,blocked_eq t (Nat.mod_modEq _ _)]

lemma controls (lb : 2 ≤ B) (ep : 0 < ε) (t : ℕ) :
    ∀ᶠ h in atTop, prediction B t ≤ block h (waiting t) + ε ∧
      block h (waiting t) ≤ prediction B t + loss B + ε := by
  filter_upwards [close lb (half_pos ep) t,NoHit.powDecay (modulus B) (half_pos ep)] with h c e
  have u := NoHit.charge (u:=id) (g:=test B t) B h
    (fun _ => NoHit.unit _) (test_eq B t) (fun _ _ eq => eq)
  change |block h (test B t) - _| ≤ _ at u
  have l : block h (test B t) ≤ block h (waiting t) :=
    div_le_div_of_nonneg_right (sum_le_sum fun _ _ => low ..) (by positivity)
  rw [discrepancy_eq] at c
  rw [predict_eq]
  constructor <;> linarith only [c,e,ep,l,(abs_le.mp u).1,(abs_le.mp u).2]

#print axioms controls

end
end FirstWeights
