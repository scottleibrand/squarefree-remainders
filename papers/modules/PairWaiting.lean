import PairFiveConclusion
import FarErdos

/-! The two-prime estimate changes the error for Erdős #11 directly.
The first t trials below start at 2, while the original question also
allows subtracting 1. The main term for the latter uses two adjacent
waiting probabilities. All interval lengths count integers of both
parities. Only odd integers enter the exceptional count. -/
namespace PairWaiting
open Finset Filter Real PairBound PairBound.Law PairBound.Correlation ShiftGap ShiftGap.Early
open scoped Classical Topology
noncomputable section

/-- A fixed waiting experiment on odd inputs at which all t powers fit. -/
def runs (t Y X : ℕ) : ℝ :=
  ((Ioc Y X).filter fun n => Odd n ∧
    ∀ i < t, 2^(1+i) < n ∧ ¬ Squarefree (n-2^(1+i))).card

/-- Failures of every legal power, including 1. -/
def exceptions (Y X : ℕ) : ℝ :=
  ((Ioc Y X).filter fun n => Odd n ∧
    ∀ e : ℕ, 2^e < n → ¬ Squarefree (n-2^e)).card

/-- Rate on odd inputs. Early.α is the corresponding rate on all integers. -/
def wait (t : ℕ) := 2*Early.α t

lemma run_count (t X : ℕ) : runs t 0 X = (Branch.count X (actual t):ℝ) := by
  unfold runs Branch.count
  congr 2
  ext n
  simp only [mem_filter,actual,BadBlock]

lemma exception_count (L X : ℕ) : exceptions (2^L) X = (Far.exceptions L X:ℝ) := by
  unfold exceptions Far.exceptions
  congr 2
  ext n
  simp only [mem_filter,Far.failure,UniversalFailure]

theorem density (t : ℕ) :
    Tendsto (fun X : ℕ => 2*runs t 0 X / X) atTop (𝓝 (wait t)) := by
  simp only [wait,mul_div_assoc,run_count]
  exact (Early.density t).const_mul 2

theorem comparison {ε : ℝ} (ep : 0 < ε) :
    ∃ γ : ℝ, 1 < γ ∧ Compare 1 γ (5/8+ε) :=
  PairInput.compare (t:=3) (y:=5) (by decide) (by decide) (by norm_num)
    PairInput.positive ε ep

/-- The initial segment of a dyadic band, with exponent zero allowed. -/
theorem from_left {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
      |exceptions (2^L) X - (X-2^L:ℕ)*((wait L+wait (L+1))/4)| ≤ C*(X:ℝ)^(5/8+ε) := by
  obtain ⟨γ,gp,law⟩ := comparison ep
  obtain ⟨C,cp,u⟩ := Far.combined gp law
  refine ⟨C,cp,?_⟩
  filter_upwards [u] with X step
  intro L lp lx hi
  rw [exception_count,show (wait L+wait (L+1))/4 = Far.mean L by unfold wait Far.mean; ring]
  exact step L lp lx hi

/-- Fixed waiting experiment, uniform in the number of legal initial trials. -/
theorem early {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → 2^t ≤ X →
      |runs t 0 X - (X-2^t:ℕ)*(wait t/2)| ≤ C*(X:ℝ)^(5/8+ε) := by
  obtain ⟨γ,gp,law⟩ := comparison ep
  obtain ⟨C,cp,h⟩ := law 3 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro t tp tx
  rw [run_count,show wait t/2 = Early.α t by unfold wait; ring]
  apply le_of_tendsto ((tendsto_const_nhds (x:=(Branch.count X (actual t):ℝ))).sub
    ((tendsto_const_nhds (x:=((X-2^t:ℕ):ℝ))).mul (Far.limit tp))).abs
  filter_upwards [eventually_ge_atTop X] with T xt
  have e := step (primes T) (Runs.cuts t) (2^t+1) (X-2^t) (Runs.score t) (primes_ok T)
    (fun a ha => by rw [pow_one]; exact (Runs.legal tp ha).trans tx)
    (Runs.size gp.le tp tx) (fun a ha => Nat.lt_succ_of_le (Runs.legal tp ha))
    (by omega) (Nat.sub_le ..) (Runs.score_ok t)
  rw [← Runs.actual_sum tp tx xt] at e
  exact e

#print axioms density
#print axioms from_left
#print axioms early
end
end PairWaiting
