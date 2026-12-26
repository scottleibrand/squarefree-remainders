import JointStatement
import WeightStatement

/-! The buffer at the two ends may depend on tolerance. At the top,
leaving only one power unused genuinely fails on a positive proportion
of each long binary interval. -/
namespace RangeStatement
open Real PowerStatement JointStatement
open scoped Classical
noncomputable section

def miss (F : ℕ → ℕ → ℝ) (K J : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ k ≥ K, k+J ≤ H n ∧ (D k n = 0 ∨ η < |fraction k n - F k n|)

def interior : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 < K ∧ few (miss (fun _ _ => 8/π^2) K K η)

def withProfile : Prop :=
  ∃ K : ℕ, 1 < K ∧ ∃ F : ℕ → ℕ → ℝ,
    (∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ B ≥ L, ∀ T, Representation.cycle B T →
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → |approx B T k n - F k n| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ q : ℕ, 0 < q ∧ ∃ g : ℕ → ℕ → ℝ,
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → g k (n+q) = g k n ∧ |g k n - F k n| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ k ≥ J, ∀ n : ℕ, 0 < n → |F k n - 8/π^2| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, 0 < J ∧ few (miss F K J η))

def obstruction : Prop :=
  (∀ m i : ℕ, i < 2^m → let n := 2^(m+3)+2*i+1
    H n = m+3 ∧ D (m+2) n = 1 ∧ 1/10 < |fraction (m+2) n - 8/π^2|) ∧
  (∀ K : ℕ, ¬few (miss (fun _ _ => 8/π^2) K 1 (1/10)))

def conclusion : Prop :=
  interior ∧ withProfile ∧ obstruction ∧ JointStatement.conclusion ∧ WeightStatement.conclusion

end
end RangeStatement
