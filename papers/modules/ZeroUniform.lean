import ZeroCheapest

/-! Discarded primes change the zero frequency by little, uniformly over the number of selected powers. -/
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

lemma bracket (low : 2 ≤ B) (le : B ≤ C) (h k : ℕ) :
    block h (blank B h k) ≤ block h (raw k) ∧
    block h (raw k) ≤ block h (blank B h k) + ZeroStatement.loss B +
      (modulus C:ℝ)/2^h + 4 * modulus B / (C:ℝ) := by
  obtain ⟨f,e⟩ := account_blank B h k
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum (fun i hi => (e i (mem_range.mp hi)).1))
    (by positivity),?_⟩
  have y := selection B C h low le f
  rw [same,same] at y
  rw [add_assoc,add_assoc,← add_assoc (ZeroStatement.loss B)]
  refine le_trans (b:=block h (fun n => blank B h k n + flag (miss B f n)))
    (div_le_div_of_nonneg_right (sum_le_sum (fun i hi => (e i (mem_range.mp hi)).2))
      (by positivity)) ?_
  rw [block,sum_add_distrib,add_div]
  exact add_le_add le_rfl y

lemma powDecay (x : ℝ) (ep : 0 < η) :
    ∀ᶠ h : ℕ in atTop, x / (2:ℝ)^h < η :=
  ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop x).eventually
    (gt_mem_nhds ep)

lemma uniform (low : 2 ≤ B) (ep : 0 < η) :
    ∀ᶠ h in atTop, ∀ k, block h (blank B h k) ≤ block h (raw k) ∧
      block h (raw k) ≤ block h (blank B h k) + ZeroStatement.loss B + η := by
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (4*modulus B)
  obtain ⟨C,le,b⟩ := ((eventually_ge_atTop B).and
    (v.eventually (gt_mem_nhds (half_pos ep)))).exists
  filter_upwards [powDecay (modulus C) (half_pos ep)] with h l k
  have a := bracket low le h k
  exact ⟨a.1,a.2.trans (by linarith only [b,l])⟩

#print axioms bracket
#print axioms uniform

end
end NoHit
