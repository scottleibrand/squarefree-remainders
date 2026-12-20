import AtomCounts

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

theorem divergent (hp : 0 < liminf proportion atTop) : ¬ Summable weight := by
  intro su
  obtain ⟨c,C,cp,nn,bd⟩ := count_slack hp
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c:=(C + ∑' i, weight i) / c) ?_ ?_
  · intro n
    by_cases h : n.Prime <;> simp [h]
  intro L
  rw [le_div_iff₀ cp,mul_comm,Finset.mul_sum]
  refine (sum_le_sum (fun p _ => unit_compare c p)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (prefix_abel _ (by simp [countDiff,qualifies,Nat.not_prime_zero]) nn bd L)
    (su.sum_le_tsum (range L) fun p _ => weight_nn p)

theorem no_positive_of_frequency (hp : 0 < liminf proportion atTop) : noPositiveClaim := by
  have no := divergent hp
  obtain ⟨c,nn,prod,lim,e⟩ := perfect_limit
  have zc : c = 0 := le_antisymm (not_lt.mp fun pos => no (e.mp pos)) nn
  subst c
  exact ⟨fun z zp m => no (answer.1.mp ⟨z,zp,m⟩),lim,prod,no⟩

end
end LocalLaw
