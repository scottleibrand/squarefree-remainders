import DigitDPStatement

/-! A total variation theorem for the set of all prime square divisors
of an eligible remainder. The finite comparison law samples one uniform
residue. Adding a prime is an independent Bernoulli step. The limiting
law and the exact cost of dropping its tail are part of the statement. -/
namespace PrimeLawStatement
open Finset Real PowerStatement JointStatement ScreenStatement DigitDPStatement
open scoped Classical
noncomputable section

def roster (B : ℕ) := (Ioc 2 B).filter Nat.Prime
def period (B : ℕ) := ∏ p ∈ roster B, p^2

instance periodNZ (B : ℕ) : NeZero (period B) :=
  ⟨(show 0 < period B from prod_pos (fun _ h => pow_pos (mem_filter.mp h).2.pos _)).ne'⟩

def clip (B : ℕ) (E : Event) (y : ℕ) := E fun p => p ≤ B ∧ hits y p
def test (B : ℕ) (E : Event) (x : ZMod (period B)) :=
  E fun p => p ∈ roster B ∧ p^2 ∣ x.val
def model (B : ℕ) (E : Event) : ℝ :=
  ((univ.filter (test B E)).card:ℝ) / period B
def retain (B : ℕ) := ∏ p ∈ roster B, (1-1/(p:ℝ)^2)
def alarm (B : ℕ) : Event := fun flags => ∃ p > B, flags p
def addHit (p : ℕ) (E : Event) : Event := fun flags => E (fun q => q = p ∨ flags q)
def rate (E : Event) (k n : ℕ) := sampleRate (fun y => E (hits y)) k n

def compute : Prop :=
  ∀ B : ℕ, ∀ E : Event, ∀ k n : ℕ, 0 < k → 0 < n →
    sampleRate (clip B E) k n =
      (query (test B E) (H (base n)) (d k n) (base n):ℝ) / D k n

def fixed : Prop :=
  ∀ B : ℕ, ∀ η : ℝ, 0 < η → ∃ K : ℕ, 0 < K ∧
    ∀ k n : ℕ, 0 < n → K ≤ k → k+K ≤ H n → 0 < D k n ∧
      ∀ E : Event, |sampleRate (clip B E) k n - model B E| ≤ η

def independent : Prop :=
  (∀ E : Event, model 0 E = if E (fun _ => False) then 1 else 0) ∧
  (∀ B : ℕ, ∀ E : Event, model (B+1) E = if 2 < B+1 ∧ (B+1).Prime then
    (1-1/((B:ℝ)+1)^2)*model B E + 1/((B:ℝ)+1)^2*model B (addHit (B+1) E)
    else model B E)

/-- The alarm event attains the worst error, uniformly over all events. -/
def optimal (μ : Event → ℝ) :=
  ∀ B : ℕ, 0 < retain B ∧ model B (alarm B) = 0 ∧
    μ (alarm B) = 1-(8/π^2)/retain B ∧
    ∀ E : Event, |μ E - model B E| ≤ μ (alarm B)

def typical (μ : Event → ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 2 < K ∧
    few (fun n => ∃ k ≥ K, k+K ≤ H n ∧
      (D k n = 0 ∨ ∃ E : Event, η < |rate E k n - μ E|))

def conclusion : Prop :=
  compute ∧ fixed ∧ independent ∧ ∃ μ : Event → ℝ,
    optimal μ ∧ (∀ η : ℝ, 0 < η → ∃ A, ∀ B ≥ A, μ (alarm B) ≤ η) ∧ typical μ

end
end PrimeLawStatement
