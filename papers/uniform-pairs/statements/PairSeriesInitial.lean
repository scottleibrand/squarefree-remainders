import PairSeriesConclusion

/-! The first summand may have a separate cutoff. With X large and
m ≤ X the same constant works for every admissible cutoff L. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset Filter
open scoped Classical Topology
noncomputable section

def initial (m L : ℕ) : ℕ :=
  ((Icc 1 L).filter (fun n => Squarefree n ∧ Squarefree (m-n))).card

def firstDifference (m L : ℕ) : ℕ :=
  ((Icc 1 L).filter (fun n => Squarefree n ∧ Squarefree (n+m))).card

lemma truncate {m L T : ℕ} (up : m ≤ T) (lt : L < m) :
    total 2 (mask 1 {0,m}) (primes T) 1 (range L) blank = (initial m L:ℝ) := by
  have shift (f : ℕ → ℝ) :
      ∑ n ∈ Icc 1 L, f n = ∑ i ∈ range L, f (i+1) := by
    rw [range_eq_Ico,sum_Ico_add',zero_add,Ico_add_one_right_eq_Icc]
  rw [Law.total,initial,← sum_boole,shift]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.add_comm 1 i]
  exact if_congr (reflected up (by omega) (by omega : i+1 < m)) rfl rfl

theorem prefixes :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ X →
      ∀ L : ℕ,
        (L < m → |(initial m L:ℝ) - L*series m| ≤ C*(X:ℝ)^(5/8+ε)) ∧
        (L+m ≤ X → |(firstDifference m L:ℝ) - L*series m| ≤ C*(X:ℝ)^(5/8+ε)) := by
  intro ε ep
  obtain ⟨C,cp,ev⟩ := PairFull.two ε ep
  refine ⟨C,cp,?_⟩
  filter_upwards [ev] with X step
  intro m mp mx L
  have card : ({0,m} : Finset ℕ).card ≤ 2 := (card_pair mp.ne).le
  have cap (a : ℕ) (ha : a ∈ ({0,m} : Finset ℕ)) : a ≤ X := by
    simp only [mem_insert,mem_singleton] at ha
    omega
  constructor
  · intro lt
    apply le_of_tendsto ((tendsto_const_nhds (x:=(initial m L:ℝ))).sub
      ((tendsto_const_nhds (x:=(L:ℝ))).mul (model_limit m))).abs
    filter_upwards [eventually_ge_atTop X] with T tx
    have e := step (primes T) {0,m} 1 L blank (primes_ok T) card cap (by omega)
      (by omega) (fun a ha => by simp only [mem_insert,mem_singleton] at ha;omega) blank_ok
    rwa [truncate (mx.trans tx) lt] at e
  intro hi
  apply le_of_tendsto ((tendsto_const_nhds (x:=(firstDifference m L:ℝ))).sub
    ((tendsto_const_nhds (x:=(L:ℝ))).mul (model_limit m))).abs
  filter_upwards [eventually_ge_atTop X] with T tx
  have e := step (primes T) {0,m} (m+1) L blank (primes_ok T) card cap (by omega)
    (by omega) (fun a ha => by simp only [mem_insert,mem_singleton] at ha;omega) blank_ok
  have d := count_differences (show m ≤ L+m by omega) (hi.trans tx)
  rw [differences,Nat.add_sub_cancel] at d
  rw [d] at e
  exact e

#print axioms prefixes
end
end PairSeries
