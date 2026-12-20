import RepresentationFiber

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! One step of the cyclic recurrence used in the finite examples. -/

lemma safe_step (B n i : ℕ) (w : List ℕ)
    (h : 2^(1+i)+a ≡ 0 [MOD modulus B]) :
    safe B n ((1+i)::w) ↔ safe B (n+a) w := by
  unfold safe
  simp only [shift_cons]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro pr
  apply forall_congr'
  intro op
  apply forall_congr'
  intro le
  have eq : 2^(1+i)+shift w+a ≡ shift w [MOD p^2] := by
    rw [add_right_comm]
    simpa using (Nat.ModEq.of_dvd (divides ⟨pr,op⟩ le) h).add_right (shift w)
  apply not_congr
  exact ⟨fun b => eq.symm.trans (b.add_right _),
    fun b => Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (eq.trans b)⟩

theorem model_step (k B T n : ℕ) (f : ℕ → ℕ)
    (h : ∀ i ∈ range T, 2^(1+i)+f i ≡ 0 [MOD modulus B]) :
    model B T (k+1) n = (∑ i ∈ range T, model B T k (n+f i)) / T := by
  simp only [model_eq,total,← sum_div,tuples_sum,pow_succ]
  rw [div_div]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro w _
  rw [safe_step B n i w (h i hi)]

lemma small_set : primes 3 = {3} := by
  ext p
  rw [prime_mem,mem_singleton]
  constructor
  · rintro ⟨⟨_,o⟩,l⟩;omega
  rintro rfl
  exact ⟨⟨Nat.prime_three,by decide⟩,le_rfl⟩

lemma mod_nine : modulus 3 = 9 := by simp [modulus,small_set]

lemma period_six : cycle 3 6 := by
  refine ⟨by decide,?_⟩
  intro p _ o l
  have : p = 3 := by omega
  subst p
  decide

lemma mean_three : expected 3 = 8/9 := by norm_num [expected,small_set]

lemma step_three (k n : ℕ) :
    model 3 6 (k+1) n =
    (model 3 6 k (n+7) + model 3 6 k (n+5) + model 3 6 k (n+1) +
     model 3 6 k (n+2) + model 3 6 k (n+4) + model 3 6 k (n+8))/6 := by
  rw [model_step k 3 6 n (fun i => 9 - (2^(1+i) % 9))]
  · norm_num [sum_range_succ]
  intro i hi
  rw [mod_nine]
  have := mem_range.mp hi
  interval_cases i <;> decide

end
end Representation
