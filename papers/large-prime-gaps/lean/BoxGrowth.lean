import BoxTerms

namespace Protected
open Real Finset
noncomputable section

def scaleOK (b K : ℝ) : Prop := 0 < K ∧ 24 * seriesCost ≤ K * decay b

theorem haveScale {b : ℝ} (hb : Budget b) : ∃ K : ℝ, scaleOK b K := by
  let x := 24*seriesCost / decay b
  refine ⟨max x 1, (lt_of_lt_of_le (by norm_num) (le_max_right ..)), ?_⟩
  exact (div_le_iff₀ hb.decay_pos).mp (le_max_left x 1)

def smallPrimes (K : ℝ) := 1/(192 * exp (2*K))

lemma smallPrimes_pos (K : ℝ) : 0 < smallPrimes K := by
  unfold smallPrimes
  positivity

lemma secondCost {b s K : ℝ} {q : ℕ} (hb : Budget b) (hk : scaleOK b K)
    (hs : 0 < s) (g : s * log q = K) :
    6 * (seriesCost/(2*s*decay b)) ≤ log q / 8 := by
  have a := hb.decay_pos
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [hk.2,congrArg (fun x => x * decay b) g]

/-- On the scale s = K/log q the total from earlier odd primes is O(q^(1/4)). -/
theorem earlier {b K : ℝ} (hb : Budget b) (hk : scaleOK b K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (s : ℝ), 0 < q → 0 < s → 4*s ≤ 1 → s*log q = K →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p < q) →
    ∏ p ∈ P, block b s p ≤ C * exp (log q/4) := by
  obtain ⟨N,hN⟩ := prime_small (smallPrimes_pos K)
  refine ⟨exp (24 * exp (2*K) * N), exp_pos _, fun q s hq hs hs' g P good => ?_⟩
  have bp (p : ℕ) (hp : p ∈ P) := block_pos hb (good p hp).2.1 hs hs'
  rw [←exp_add,← log_le_iff_le_exp (prod_pos bp),log_prod (fun p hp => (bp p hp).ne')]
  have cmp (p) (hp : p ∈ P) : s*log p ≤ K := by
    obtain ⟨a,_,u⟩ := good p hp
    apply le_trans _ g.le
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr a.pos) (Nat.cast_le.mpr u.le)) hs.le
  refine (sum_le_sum (fun p hp => block_cost hb (good p hp).2.1 hs hs' (cmp p hp))).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have t := mul_pos (show 0 < 2*s by positivity) hb.decay_pos
  have H := exp_product t P (fun p h => (good p h).1.two_le)
  have U := hN q hq P (fun p h => ⟨(good p h).1,(good p h).2.2.le⟩)
  have eq : 24 * exp (2*K) * (N + smallPrimes K * log q) =
      24 * exp (2*K) * N + log q / 8 := by
    unfold smallPrimes
    field_simp
    ring
  have cost := (mul_le_mul_of_nonneg_left U
    (by positivity : 0 ≤ 24 * exp (2*K))).trans_eq eq
  linarith only [cost,H,secondCost hb hk hs g]

#print axioms earlier
end
end Protected
