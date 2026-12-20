import RepresentationProjection

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The normalized coarse model is exactly the mean of the normalized
fine model on each lift of a residue class. -/

theorem projection (le : D ≤ B) (odd : Odd a) (T k : ℕ) :
    ∃ M : ℕ, ∃ _ : NeZero M, ∃ g : ZMod M → ℕ,
      (∀ x, Odd (g x) ∧ g x ≡ a [MOD modulus D]) ∧
      (∑ x, model B T k (g x)) =
        (M:ℝ)*(factor (primes B \ primes D)*model D T k a) := by
  let S := primes B \ primes D
  let M := ∏ q ∈ S, q^2
  have prim : ∀ p ∈ S, Nat.Prime p := fun _ hp => (prime_mem.mp (mem_sdiff.mp hp).1).1.1
  have mp : 0 < M := prod_pos fun _ h => pow_pos (prim _ h).pos _
  let _ : NeZero M := ⟨mp.ne'⟩
  let g := fun x : ZMod M => (Nat.chineseRemainder (diff_coprime D B) a x.val).val
  have left (x : ZMod M) : g x ≡ a [MOD 2*modulus D] :=
    (Nat.chineseRemainder (diff_coprime D B) a x.val).property.1
  have right (x : ZMod M) : g x ≡ x.val [MOD M] :=
    (Nat.chineseRemainder (diff_coprime D B) a x.val).property.2
  have coarse (x : ZMod M) : g x ≡ a [MOD modulus D] :=
    Nat.ModEq.of_dvd (dvd_mul_left ..) (left x)
  refine ⟨M,inferInstance,g,fun x => ⟨Nat.odd_iff.mpr ?_,coarse x⟩,?_⟩
  · exact Eq.trans (Nat.ModEq.of_dvd (dvd_mul_right ..) (left x) : g x ≡ a [MOD 2])
      (Nat.odd_iff.mp odd)
  have eq (w : List ℕ) :
      ∑ x, flag (safe B (g x) w) = (M:ℝ)*factor S * flag (safe D a w) := by
    rw [← rest_volume prim (show M = ∏ q ∈ S, q^2 from rfl) (shift w),volume,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [safe_split le _ _ _ (coarse x) (right x),flag_and,mul_comm]
    rfl
  simp only [model_eq,total,← sum_div]
  rw [sum_comm]
  simp_rw [eq]
  rw [← mul_sum,div_eq_mul_inv,div_eq_mul_inv]
  ring

lemma between_averages {M : ℕ} [NeZero M] (g : ZMod M → ℝ)
    {c : ℝ} (eq : ∑ x, g x = (M:ℝ)*c) :
    (∃ x, g x ≤ c) ∧ (∃ x, c ≤ g x) := by
  have z : ∑ _ : ZMod M, c = (M:ℝ)*c := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  constructor
  · by_contra! bad
    have := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => bad x)
    linarith only [eq,z,this]
  by_contra! bad
  have := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => bad x)
  linarith only [eq,z,this]

end
end Representation
