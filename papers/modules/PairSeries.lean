import PairSeriesTail
import PairSeriesCount

/-! The uniform finite comparison gives both correlations with exactly
the same constant. The cutoff T tends to infinity with X and m fixed. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset Filter
open scoped Classical Topology
noncomputable section

theorem from_compare (h : PairSeries.compare) : result := by
  intro ε ep
  obtain ⟨C,cp,ev⟩ := h ε ep
  refine ⟨C,cp,?_⟩
  filter_upwards [ev] with X step
  intro m mp mx
  have card : ({0,m} : Finset ℕ).card ≤ 2 := (card_pair mp.ne).le
  have cap : ∀ a ∈ ({0,m} : Finset ℕ), a ≤ X := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    omega
  constructor
  · apply le_of_tendsto ((tendsto_const_nhds (x:=(sums m:ℝ))).sub
      ((tendsto_const_nhds (x:=((m-1:ℕ):ℝ))).mul (model_limit m))).abs
    filter_upwards [eventually_ge_atTop X] with T tx
    have e := step (primes T) {0,m} 1 (m-1) blank (primes_ok T) card cap (by omega)
      (by omega) (fun a ha => by simp only [mem_insert,mem_singleton] at ha; omega) blank_ok
    rwa [count_sums (mx.trans tx)] at e
  apply le_of_tendsto ((tendsto_const_nhds (x:=(differences X m:ℝ))).sub
    ((tendsto_const_nhds (x:=((X-m:ℕ):ℝ))).mul (model_limit m))).abs
  filter_upwards [eventually_ge_atTop X] with T tx
  have e := step (primes T) {0,m} (m+1) (X-m) blank (primes_ok T) card cap (by omega)
    (by omega) (fun a ha => by simp only [mem_insert,mem_singleton] at ha; omega) blank_ok
  rwa [count_differences mx tx] at e

#print axioms from_compare
end
end PairSeries
