import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-! Finite entropy accounting for a flag of coordinate prefixes.
All information-theoretic input is explicit in the lower bound on H.
The scalar positive-prefix condition includes the final reserve. -/
namespace Rigidity
open Finset
variable {I J : Type*} [Fintype J] [LinearOrder J]

/-- If a vector with last nonzero coordinate i already belongs to a
space, enlarging the space cannot make that pivot disappear. -/
theorem pivotPersists [LinearOrder I] {U V : Set (I → ℚ)} (h : U ⊆ V) {i : I}
    (hp : ∃ x ∈ U, x i ≠ 0 ∧ ∀ j, i < j → x j = 0) :
    ∃ x ∈ V, x i ≠ 0 ∧ ∀ j, i < j → x j = 0 := by
  obtain ⟨x, hx, hi⟩ := hp
  exact ⟨x, h hx, hi⟩

/-- Each missing pivot is charged on a nonempty prefix beginning at
its activation. At the last stage the terminal penalty is included. -/
theorem missingPrefix (a : J) (m : J → Prop) [DecidablePred m]
    (ha : ∀ j, m j → a ≤ j)
    (hm : ∀ j k, a ≤ j → j ≤ k → m k → m j)
    (f : J → ℝ)
    (h : ∀ k, a ≤ k → 0 < ∑ j : J, if a ≤ j ∧ j ≤ k then f j else 0)
    (he : ∃ j, m j) :
    0 < ∑ j : J, if m j then f j else 0 := by
  let s := univ.filter m
  have hn : s.Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let k := s.max' hn
  have hk : m k := (mem_filter.mp (s.max'_mem hn)).2
  have heq (j : J) : m j ↔ a ≤ j ∧ j ≤ k := by
    refine ⟨fun hj => ⟨ha j hj, le_max' s j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩, ?_⟩
    exact fun hj => hm j k hj.1 hj.2 hk
  simp_rw [heq]
  exact h k (ha _ hk)

/-- Sum all pivot tests, including the terminal charges. The hypothesis
chain states the conditional entropy bound for each quotient. -/
theorem flagSurplus [Fintype I] (a : I → J) (m : I → J → Prop) [∀ i, DecidablePred (m i)]
    (ha : ∀ i j, m i j → a i ≤ j)
    (hm : ∀ i j k, a i ≤ j → j ≤ k → m i k → m i j)
    (proper : ∃ i j, m i j)
    (t penalty H : J → ℝ) (h : I → J → ℝ)
    (ht : ∀ j, 0 ≤ t j)
    (chain : ∀ j, (∑ i, if m i j then h i j else 0) ≤ H j)
    (positive : ∀ i k, a i ≤ k → 0 < ∑ j : J, if a i ≤ j ∧ j ≤ k
      then t j * (h i j - 1) - penalty j else 0) :
    0 < ∑ j, (t j * H j - (t j + penalty j) *
      ∑ i, if m i j then (1:ℝ) else 0) := by
  let f (i : I) (j : J) := t j * (h i j - 1) - penalty j
  have hp (i : I) : (∃ j, m i j) → 0 < ∑ j, if m i j then f i j else 0 :=
    missingPrefix (a i) (m i) (ha i) (hm i) (f i) (positive i)
  have hs : 0 < ∑ i, ∑ j, if m i j then f i j else 0 := by
    apply sum_pos'
    · intro i _
      by_cases e : ∃ j, m i j
      · exact (hp i e).le
      push Not at e
      simp [e]
    obtain ⟨i,hi⟩ := proper
    exact ⟨i,mem_univ _,hp i hi⟩
  rw [sum_comm] at hs
  refine hs.trans_le (sum_le_sum ?_)
  intro j _
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left (chain j) (ht j)) (le_refl _))
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : m i j <;> simp [hi, f]
  linarith

end Rigidity
