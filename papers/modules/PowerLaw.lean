import PowerTransfer
import RepresentationConstant
import RepresentationBias

/-! A periodic-limit profile for exactly k powers, on all positive inputs. -/
namespace PowerCounts
open AllMultipleQuestion Representation Real
noncomputable section
variable {k n B T : ℕ}

def profile := liftProfile limitModel
def finiteProfile (B T : ℕ) := liftProfile (model B T)

/-- At a finite cutoff the parity split increases an admissible period by
at most a factor four. We state this on positive inputs only. -/
theorem period (hn : 0 < n) (B T k : ℕ) :
    finiteProfile B T k (n + 4*modulus B) = finiteProfile B T k n := by
  have div : 4 ∣ n + 4*modulus B ↔ 4 ∣ n := by omega
  have par : Odd (n + 4*modulus B) ↔ Odd n := by simp only [Nat.odd_iff];omega
  have d : dimension k (n + 4*modulus B) = dimension k n := by simp only [dimension,div]
  unfold finiteProfile liftProfile
  rw [d]
  symm
  apply periodic _ T _
  by_cases o : Odd n
  · rw [core,core,ite_eq_left o,ite_eq_left (par.mpr o)]
    rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  have e : core (n + 4*modulus B) = core n + 2*modulus B := by
    simp only [core,div,par,ite_eq_right o]
    split <;> omega
  rw [e,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
  exact dvd_mul_left _ _

theorem distribution : ∃ K : ℕ, 1 < K ∧
    (∀ η : ℝ, 0 < η → ∃ D : ℕ, ∀ B ≥ D, ∀ T, cycle B T →
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → |finiteProfile B T k n - profile k n| ≤ η) ∧
    (∀ k ≥ K, ∀ η : ℝ, 0 < η →
      negligible (fun n => η < |frequency k n - profile k n|)) := by
  obtain ⟨K,kp,uniform,typical⟩ := refined
  refine ⟨K+1,by omega,?_,?_⟩
  · intro η ep
    obtain ⟨D,ok⟩ := uniform η ep
    refine ⟨D,fun B ge T per k hk n hn => ok B ge T per (dimension k n)
      (by unfold dimension;split <;> omega) (core n) (cases_core hn).1⟩
  intro k hk η ep
  exact lift_law limitModel (by omega) ep fun d lo _ => typical d (by omega) _ (by positivity)

theorem many : ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 < K ∧ ∀ k ≥ K,
    (∀ n : ℕ, 0 < n → |profile k n - 8/π^2| ≤ η) ∧
    negligible (fun n => η < |frequency k n - 8/π^2|) := by
  intro η pos
  obtain ⟨K,kp,est⟩ := Representation.constant (η/2) (by positivity)
  refine ⟨K+1,by omega,fun k hk => ⟨fun n hn => ?_,?_⟩⟩
  · have d : K ≤ dimension k n := by unfold dimension;split <;> omega
    exact ((est _ d).1 (core n) (cases_core hn).1).trans (by linarith)
  exact lift_law (fun _ _ => 8/π^2) (by omega) pos fun d lo _ => (est d (by omega)).2

#print axioms period
#print axioms distribution
#print axioms many
end
end PowerCounts
