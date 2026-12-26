import PowerStatement
import LayerStatement
import RepresentationQuestion

/-! The two actual counts agree. D counts choices of distinct powers that
leave a positive remainder not divisible by four. The modular model always
samples with replacement, in the free dimension of the odd input. -/
namespace JointStatement
open Real PowerStatement LayerStatement
open scoped Classical
noncomputable section

def D (k n : ℕ) := eligible (H n) k n
def fraction (k n : ℕ) := (U k n:ℝ) / D k n
def base (n : ℕ) := if Odd n then n else if 4 ∣ n then n/2-1 else n/2
def approx (B T k n : ℕ) := Representation.model B T (d k n) (base n)

def fails (F : ℕ → ℕ → ℝ) (K c : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ k ≥ K, k ≤ H n ∧ H n ≤ c*(H n-k) ∧
    (D k n = 0 ∨ η < |fraction k n - F k n|)

def growingLaw : Prop :=
  ∀ c : ℕ, 0 < c → ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 < K ∧
    few (fails (fun _ _ => 8/π^2) K c η)

def simultaneous : Prop :=
  ∃ K : ℕ, 1 < K ∧ ∃ F : ℕ → ℕ → ℝ,
    (∀ B, ∃ T, Representation.cycle B T) ∧
    (∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ B ≥ L, ∀ T, Representation.cycle B T →
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → |approx B T k n - F k n| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ q : ℕ, 0 < q ∧ ∃ g : ℕ → ℕ → ℝ,
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → g k (n+q) = g k n ∧ |g k n - F k n| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ k ≥ J, ∀ n : ℕ, 0 < n → |F k n - 8/π^2| ≤ η) ∧
    (∀ c : ℕ, 0 < c → ∀ η : ℝ, 0 < η → few (fails F K c η))

def conclusion : Prop :=
  (∀ k n : ℕ, U k n = wins (H n) k n) ∧
  growingLaw ∧ simultaneous ∧ LayerStatement.conclusion ∧ PowerStatement.conclusion

end
end JointStatement
