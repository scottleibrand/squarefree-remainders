import DefectSplit

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

def deep (n e : ℕ) (δ : ℝ) :=
  2^e < n ∧ ∃ u : ℕ, u^2 ∣ n-2^e ∧ (n:ℝ)^δ ≤ u

/-- The only property of a height bound that we need to control square divisors. -/
def RemInput : Prop := ∀ (B : ℝ) {δ : ℝ}, 0 < δ →
    ∃ D : ℕ, ∀ (n : ℕ) (S T : Finset ℕ) (a : ℕ → ℕ), 1 < n →
      weight S ≤ B*log n → Set.InjOn a ↑T →
      (∀ i ∈ T, 0 < a i ∧ a i < n ∧ Nat.Coprime (a i) n ∧
        (a i).primeFactors ⊆ S ∧ radicalLog (n-a i) ≤ (1-δ)*log n) →
      T.card ≤ D

/-- A uniform cap, with no reference to heights or exceptional polynomials. -/
def SquareCap : Prop := ∀ {δ : ℝ}, 0 < δ →
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, deep n e δ) → T.card ≤ D

theorem HeightInput.rem (v : HeightInput) : RemInput := fun B {_} dp => rem_budget v B dp

theorem powers_of_rem (v : RemInput) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, 2^e < n ∧ radicalLog (n-2^e) ≤ (1-δ)*log n) →
      T.card ≤ D := by
  obtain ⟨D,b⟩ := v 1 dp
  refine ⟨D,?_⟩
  intro n T odd h
  rcases T.eq_empty_or_nonempty with eq|⟨e,he⟩
  · simp [eq]
  have np : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) (h e he).1
  have h2 : weight (2:ℕ).primeFactors ≤ 1*log n := by
    simpa [radicalLog] using (rad_le (by decide : 0 < 2)).trans
      (log_le_log (by norm_num) (Nat.cast_le.mpr (show 2 ≤ n from np)))
  refine b n _ T (fun i => 2^i) np h2 (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn ?_
  intro i hi
  refine ⟨by positivity,(h i hi).1,(Nat.coprime_two_left.mpr odd).pow_left i,?_,(h i hi).2⟩
  by_cases z : i = 0
  · simp [z]
  rw [Nat.primeFactors_pow _ z]

theorem squares_of_rem (v : RemInput) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, deep n e δ) → T.card ≤ D := by
  obtain ⟨D,b⟩ := powers_of_rem v dp
  refine ⟨D,?_⟩
  intro n T odd h
  apply b n T odd
  intro e he
  obtain ⟨l,u,fac,big⟩ := h e he
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l)
  have p := rpow_pos_of_pos np δ
  have up := Nat.cast_pos.mp (p.trans_le big)
  have t := log_le_log p big
  rw [log_rpow np] at t
  have m := Nat.sub_pos_of_lt l
  refine ⟨l,?_⟩
  linarith only [rad_square m up fac,
    log_le_log (Nat.cast_pos.mpr m) (Nat.cast_le.mpr (Nat.sub_le n (2^e))),t]

theorem RemInput.cap (v : RemInput) : SquareCap := fun {_} dp => squares_of_rem v dp
theorem HeightInput.cap (v : HeightInput) : SquareCap := v.rem.cap

theorem power_radicals (v : HeightInput) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, 2^e < n ∧ radicalLog (n-2^e) ≤ (1-δ)*log n) →
      T.card ≤ D := by
  exact powers_of_rem v.rem dp

theorem large_squares (v : HeightInput) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, deep n e δ) → T.card ≤ D := by
  exact v.cap dp

/-- Includes the zeroth exponent and arbitrary composite square divisors. -/
theorem count_all (v : HeightInput) {δ : ℝ} (dp : 0 < δ) :
    ∃ D : ℕ, ∀ n : ℕ, Odd n → ((range n).filter fun e => deep n e δ).card ≤ D := by
  obtain ⟨D,b⟩ := large_squares v dp
  exact ⟨D,fun n odd => b n _ odd fun _ h => (mem_filter.mp h).2⟩

#print axioms RemInput.cap
#print axioms HeightInput.cap
#print axioms power_radicals
#print axioms large_squares
#print axioms count_all
end
end Defect
