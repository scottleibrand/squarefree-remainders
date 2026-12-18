import Results
namespace Sieve.Finish

/-- The scan may emit extra odd candidates, which must also be cleared. -/
theorem extend14 (old : Census14) (xs : List ℕ) (u : ℕ)
    (coverage : ∀ n ∈ failures 14, N < n → n < u → n ∈ xs)
    (checked : ∀ n ∈ xs, Certify.Good 15 n) :
    ∀ n ∈ failures 15, u ≤ n := by
  intro n hn
  obtain ⟨h1, ho, bad⟩ := hn
  by_contra! lt
  by_cases early : n ≤ N
  · exact bad (throughN old h1 ho early)
  have oldbad : n ∈ failures 14 := by
    refine ⟨h1, ho, ?_⟩
    rintro ⟨i, hi, hle, hlt, hs⟩
    exact bad ⟨i, hi, by omega, hlt, hs⟩
  exact bad (checked n (coverage n oldbad (by omega) lt))

theorem certify15 (old : Census14) (xs : List ℕ)
    (coverage : ∀ n ∈ failures 14, N < n → n < T → n ∈ xs)
    (checked : ∀ n ∈ xs, Certify.Good 15 n) :
    IsLeast (failures 15) T :=
  ⟨nextWitness, fun _ hn => extend14 old xs T coverage checked _ hn⟩
end Sieve.Finish
#print axioms Sieve.Finish.certify15
