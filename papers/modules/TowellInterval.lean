import TowellModel

/-! Embed an odd interval into a full interval. Setting aside two initial
terms accommodates the parity probes even when the first input is one.
The final odd input is also the last integer tested in the full interval. -/
namespace TowellComparison
open TowellStatement Finset PairBound.Law PairBound.Correlation Filter
open scoped Classical
noncomputable section

variable {P H U : Finset ℕ} {b N p q h t n X : ℕ} {F : Score} {S : Record}

lemma pairs (P H : Finset ℕ) (F : Score) (odd : Odd b) (N : ℕ) :
    total 2 (mask 1 (probes H)) (insert 2 P) (b+3) (range (2*N)) (test P H F) =
    sample P H (b+4) N F := by
  have ob := Nat.odd_iff.mp odd
  unfold PairBound.Law.total sample
  induction N with
  | zero => simp
  | succ N ih =>
    have first : ¬ Odd (b+3+2*N) := by rw [Nat.odd_iff];omega
    have second : Odd (b+3+(2*N+1)) := by rw [Nat.odd_iff];omega
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih,
      actual,actual,ite_eq_right first,ite_eq_left second,add_zero,show b+3+(2*N+1)=b+4+2*N by omega]

lemma sample_step (P H : Finset ℕ) (b N : ℕ) (F : Score) :
    sample P H b (N+1) F = sample P H (b+2) N F + F (observed P H b) := by
  unfold sample
  rw [sum_range_succ']
  simp only [mul_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show b+2*(i+1)=b+2+2*i by omega]

lemma discard (pr : Primes P) (ok : ∀ s, |F s| ≤ 1) (H : Finset ℕ) (b N : ℕ) :
    |sample P H b (N+1) F - ↑(N+1:ℕ) * model P H F| ≤
    |sample P H (b+2) N F - N * model P H F| + 2 := by
  rw [sample_step,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_add_comm]
  apply (abs_add_le ..).trans
  exact add_le_add le_rfl ((abs_sub ..).trans
    ((add_le_add (ok _) (model_bound pr H ok)).trans (by norm_num)))

lemma pad_bound (H : Finset ℕ) {D γ : ℝ} (gp : 1 < γ) (xp : 2 ≤ X)
    (size : (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ) :
    ((probes H).card:ℝ) ≤ (D+2)*(Nat.log 2 X:ℝ)^γ := by
  have a : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa)
  have b : 1 ≤ (Nat.log 2 X:ℝ)^γ := Real.one_le_rpow (by exact_mod_cast a) (by linarith)
  have c : (probes H).card ≤ H.card+2 := by
    unfold probes
    have := card_insert_le 0 (insert 2 H)
    have := card_insert_le 2 H
    omega
  apply le_trans (by exact_mod_cast c : ((probes H).card:ℝ) ≤ (H.card:ℝ)+2)
  rw [add_mul]
  exact add_le_add size (by linarith)

lemma padded_primes (pr : Primes P) : Primes (insert 2 P) := by
  intro p hp
  rcases mem_insert.mp hp with rfl|m
  · exact Nat.prime_two
  exact pr _ m

lemma padded_shifts (lo : ∀ h ∈ H, h < b) : ∀ a ∈ probes H, a < b+3 := by
  intro h hh
  simp only [probes,mem_insert] at hh
  rcases hh with rfl|rfl|m
  · omega
  · omega
  have := lo h m
  omega

end
end TowellComparison
