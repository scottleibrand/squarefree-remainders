import RepresentationTuples

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The number of initial convolutions is independent of the error.
Only the cutoff depends on the desired accuracy. -/

lemma ordinary_tail (dp : 0 < δ) :
    ∃ D : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, Allowed q ∧ D < q) →
      ∑ q ∈ S, base q ≤ δ := by
  let f := fun q => if Allowed q then base q else (0:ℝ)
  have posf (q : ℕ) : 0 ≤ f q := by unfold f base;split <;> positivity
  have su : Summable f := by
    apply summable_of_sum_le (c:=8/25 + (1/192 + 1/128)) posf
    intro U
    unfold f
    rw [← sum_filter]
    exact base_bound fun q hq => (mem_filter.mp hq).2
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp su δ dp
  refine ⟨F.sup id,fun S hS => ?_⟩
  have dis : Disjoint S F := disjoint_left.mpr fun x hx hf =>
    (hS x hx).2.not_ge (le_sup (f:=id) hf)
  have le := hF S dis
  rw [norm_of_nonneg (sum_nonneg (fun q _ => posf q)),
    sum_congr rfl (g:=base) (fun q hq => ite_eq_left (hS q hq).1)] at le
  exact le.le

structure Tail (r B : ℕ) (δ : ℝ) : Prop where
  ordinary : ∀ S : Finset ℕ, (∀ q ∈ S, Allowed q ∧ B < q) → ∑ q ∈ S, base q ≤ δ
  flat : ∀ q : ℕ, exceptional q → B < q → high r q
  total : ∀ S : Finset ℕ, (∀ q ∈ S, exceptional q ∧ B < q) →
    ∑ q ∈ S, (2:ℝ)^r * bound q ≤ δ^2

theorem tails : ∃ r : ℕ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ D : ℕ,
    ∀ B ≥ D, Tail r B δ := by
  obtain ⟨r,T,rp,_,flat⟩ := flatten
  refine ⟨r,rp,fun δ dp => ?_⟩
  obtain ⟨H,hH⟩ := exists_nat_gt T
  obtain ⟨U,prim⟩ := ordinary_tail dp
  obtain ⟨V,tail⟩ := order_tail (show 0 < δ^2/2^r by positivity)
  refine ⟨max U (2^(max H V)), fun B big => ?_⟩
  have order (q : ℕ) (h : exceptional q) (l : B < q) : max H V < ord q := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact lt_trans (lt_of_le_of_lt ((le_max_right ..).trans big) l) (q_bound h)
  constructor
  · exact fun S h => prim S fun q hq =>
      ⟨(h q hq).1,((le_max_left ..).trans big).trans_lt (h q hq).2⟩
  · intro q hq l _
    have eq : size (Spread.Binary.powers q) = (ord q:ℝ) := by rw [size,card_powers hq]
    have large : (H:ℝ) ≤ ord q := by
      exact_mod_cast (le_max_left ..).trans (order q hq l).le
    rw [bound,← eq]
    exact flat q _ _ (regular hq) (eq.symm ▸ hH.le.trans large)
  intro S h
  rw [← mul_sum,mul_comm,← le_div_iff₀ (by positivity)]
  exact tail _ fun q hq =>
    ⟨(h q hq).1,(le_max_right ..).trans_lt (order q (h q hq).1 (h q hq).2)⟩

end
end Representation
