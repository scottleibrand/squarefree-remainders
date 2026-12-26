import PowerSimultaneous
import LayerConclusion

/-! Black-box interface to the earlier analytic result. Select the suffix
length once, then make the omitted mass as small as desired by moving
the finite prime threshold. The order of these choices matters. -/
namespace JointCounts
open Finset Filter Spread Representation
open scoped Classical
noncomputable section
variable {H B T j n : ℕ} {δ : ℝ}

def lost (B j n : ℕ) :=
  let L := Nat.log 2 n
  total L j (safe B n) - total L j (represents n)

def atypical (B j : ℕ) (δ : ℝ) (n : ℕ) :=
  Odd n ∧ δ*(Nat.log 2 n:ℝ)^j < lost B j n

lemma complete_cycles (tp : cycle B T) (jp : 0 < j) (dp : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
    total (Nat.log 2 n) j (safe B n) ≤
      (model B T j n + δ)*(Nat.log 2 n:ℝ)^j := by
  cases j with
  | zero => omega
  | succ m =>
    obtain ⟨J,h⟩ := eventually_atTop.mp (eventually_ready tp.1 dp m 0)
    refine ⟨2^J,fun n hn => ?_⟩
    let L := Nat.log 2 n
    let R := cutLength m T L
    have prep := h L (Nat.le_log_of_pow_le (by decide) hn)
    have hp : 0 < L := lt_of_lt_of_le (Nat.succ_pos _) prep.high
    have le : R ≤ L := cut_small ..
    have eq := (total_gap le (m+1) (safe B n)).2
    rw [full_cycle tp (show T ∣ R from dvd_mul_right ..)] at eq
    have grow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ R)
      (show (R:ℝ) ≤ L by exact_mod_cast le) (m+1)) (model_range tp.1 B (m+1) n).1
    rw [add_mul]
    exact eq.trans (add_le_add grow (cutoff_cost hp prep.trim))

lemma actual_count_one (n j : ℕ) (lt : 2 ≤ n) :
    actual j n * (Nat.log 2 n:ℝ)^j = total (Nat.log 2 n) j (represents n) := by
  have ge : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa)
  rw [actual_eq,div_mul_cancel₀ _ (by positivity)]

theorem fixed_suffix : ∃ j : ℕ, 0 < j ∧ ∀ δ : ℝ, 0 < δ → ∃ D : ℕ,
    ∀ B ≥ D, negligible (atypical B j δ) := by
  obtain ⟨j,jp,law⟩ := Representation.answer.2
  refine ⟨j,jp,?_⟩
  intro δ dp
  have e : 0 < δ/2 := by positivity
  obtain ⟨D,h⟩ := law j le_rfl _ e
  refine ⟨D,fun B big => ?_⟩
  let T := (modulus B).totient
  have per : cycle B T := common_cycle B
  have rare := h B big T per
  obtain ⟨N,q⟩ := complete_cycles per jp e
  refine PowerCounts.combine (N:=N+2) rare rare ?_
  rintro n large ⟨odd,bad⟩
  refine Or.inl ⟨odd,?_⟩
  by_contra! small
  have a := (abs_le.mp small).1
  have s := mul_le_mul_of_nonneg_right a
    (show 0 ≤ (Nat.log 2 n:ℝ)^j by positivity)
  unfold lost at bad
  dsimp only at bad
  linarith only [s,bad,q n (by omega),actual_count_one n j (by omega)]

#print axioms fixed_suffix
end
end JointCounts
