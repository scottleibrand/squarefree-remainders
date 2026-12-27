import OddRunAccept

/-! All initial lists of proper groups at distinct odd primes. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {A B C P T : ℕ}

lemma tests_all (h : r ≤ 18) : test r := by
  interval_cases r
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18

theorem primes_active (v : proper Q f) (odd : ∀ p ∈ Q, 3 ≤ p)
    (money : weight f Q ≤ r) (act : ∀ p ∈ Q, 0 < (f p).card)
    (u : unitStep Q d) (a : ℕ) : 0 < count Q f (width r) a d := by
  by_cases h : 19 ≤ r
  · exact above_eighteen h v odd money u a
  have e : proper ∅ f := by simp [proper]
  have z : Disjoint (∅ : Finset ℕ) Q := disjoint_empty_left _
  have s : unitStep (∅ ∪ Q) d := by simpa using u
  have first : History ∅ f [] := by
    constructor
    · simp [tracked,pairBounds]
    · simp
    simp
  have passed : verify (width r) r 3 [] [5,7,11,13,17,19,23] :=
    tests_all (by omega)
  have w := small_bound (a := a) passed (by decide) (by decide) first e v z s odd money act
  simpa using w

theorem prime_escape (v : proper Q f) (odd : ∀ p ∈ Q, 3 ≤ p)
    (money : weight f Q ≤ r) (u : unitStep Q d) (a : ℕ) :
    ∃ i < width r, ok Q f (a+d*i) := by
  let S := Q.filter (fun p => 0 < (f p).card)
  have sub : S ⊆ Q := filter_subset _ _
  have f' : proper S f := fun p h => v p (sub h)
  have odd' : ∀ p ∈ S, 3 ≤ p := fun p h => odd p (sub h)
  have cost : weight f S ≤ r := le_trans (sum_le_sum_of_subset sub) money
  have step : unitStep S d := fun p h => u p (sub h)
  have w := primes_active f' odd' cost (fun p h => (mem_filter.mp h).2) step a
  by_contra! failed
  have z : count S f (width r) a d = 0 := by
    apply sum_eq_zero
    intro i hi
    apply ite_eq_right
    intro h
    apply failed i (mem_range.mp hi)
    intro p hp bad
    have positive := card_pos.mpr (show (f p).Nonempty from ⟨_,bad⟩)
    exact h p (mem_filter.mpr ⟨hp,positive⟩) bad
  omega

#print axioms prime_escape
end OddRun
