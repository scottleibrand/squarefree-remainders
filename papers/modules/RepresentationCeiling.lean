import RepresentationThree

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! One-sided upper approximation has no thin-row error or
lower bound on the positive number of powers. -/

theorem pointwise_upper (per : cycle B T) (kp : 0 < k) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, actual k n ≤ model B T k n + ε := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨J,h⟩ := eventually_atTop.1 (eventually_ready per.1 ep m 0)
    refine ⟨2^J,fun n hn => ?_⟩
    let H := Nat.log 2 n
    let L := cutLength m T H
    have prep := h H (Nat.le_log_of_pow_le (by decide) hn)
    have hp : 0 < H := lt_of_lt_of_le (Nat.succ_pos _) prep.high
    have le : L ≤ H := cut_small ..
    have trim := cutoff_cost hp prep.trim
    have c := (total_gap le (m+1) (represents n)).2.trans
      (add_le_add (below B L (m+1) n) le_rfl)
    have d : T ∣ L := dvd_mul_right _ _
    rw [full_cycle per d] at c
    have g := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L)
       (show (L:ℝ) ≤ H by exact_mod_cast le) (m+1)) (model_range per.1 B (m+1) n).1
    rw [actual_eq]
    apply (div_le_iff₀ (by positivity : 0 < (H:ℝ)^(m+1))).mpr
    rw [add_mul]
    exact c.trans (add_le_add g trim)

lemma normalized_band (le : D ≤ B) (odd : Odd a)
    (coarse : cycle D L) (fine : cycle B T) (k : ℕ) :
    let μ := (model D L k a / expected D)*expected B
    (∃ b : ℕ, Odd b ∧ b ≡ a [MOD modulus D] ∧ model B T k b ≤ μ) ∧
    (∃ b : ℕ, Odd b ∧ b ≡ a [MOD modulus D] ∧ μ ≤ model B T k b) := by
  obtain ⟨M,hM,g,left,eq⟩ := projection le odd T k
  have e : factor (primes B \ primes D)*model D T k a =
      model D L k a / expected D * expected B := by
    rw [independent (enlarge fine le) coarse,split_expected le]
    have := expected_pos D
    field_simp
  rw [e] at eq
  obtain ⟨⟨u,low⟩,⟨v,high⟩⟩ := between_averages (fun x => model B T k (g x)) eq
  exact ⟨⟨_,(left u).1,(left u).2,low⟩,⟨_,(left v).1,(left v).2,high⟩⟩

lemma modulus_dvd (le : D ≤ B) : modulus D ∣ modulus B := by
  apply prod_dvd_prod_of_subset
  intro q hq
  exact prime_mem.mpr ⟨(prime_mem.mp hq).1,(prime_mem.mp hq).2.trans le⟩

end
end Representation
