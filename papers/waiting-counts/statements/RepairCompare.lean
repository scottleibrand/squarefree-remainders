import RepairTotal

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap

/-- A finite error with a relative part, even for extremely rare events. -/
theorem finite (law : Uniform X η C) (nx : (N:ℝ) ≤ X)
    (w : Window j U H T) (bank : Bank (primes T) U A Y)
    (xp : 1 < X) (ep : 0 < η) (cut : ⌊X^η⌋₊ = T) (tm : T ≤ M)
    (cap : (H.card:ℝ) ≤ C*log X) (capU : (U.card:ℝ) ≤ C*log X)
    (height : ∀ e ∈ U, (2:ℝ)^e ≤ X)
    (d : DeepLimit η K) (en : width η ≤ K)
    (legal : ∀ i < N, ∀ e ∈ U, 2^e < b+i) (hi : ∀ i < N, ((b+i:ℕ):ℝ) ≤ X) :
    |measured j U b N - N * prob (mask 1 H) j U (primes M)| ≤
      (C*log X*(1+Y^4)^K/T)*(N * prob (mask 1 H) j U (primes M)) +
      Repair.slack X η*(1+C*log X*Law.cost (1+η)) := by
  let P := prob (mask 1 H) j U (primes M)
  let Q := prob (mask 1 H) j U (primes T)
  have pn : 0 ≤ P := forecast_nn j U H M 0
  have bp := (Nat.cast_nonneg H.card).trans cap
  have sz : (T:ℝ) ≤ X^η := cut ▸ Nat.floor_le (by positivity : 0 ≤ X^η)
  have g := direct law xp.le nx sz cap j b U
  obtain ⟨a,c⟩ := truncate bank w.tp tm w.inc height xp ep cut.le j
  have cs : 0 ≤ Law.cost (1+η) := tsum_nonneg fun _ => by unfold Law.decay;positivity
  have sp : 0 ≤ Repair.slack X η := by unfold Repair.slack;positivity
  have low : (∑ i ∈ range N, obs j U H T 0 (b+i)) ≤ measured j U b N :=
    sum_le_sum fun i m => w.lower (legal i (mem_range.mp m))
  have u := addition law nx sz cap ep w d cut.le legal hi
  have f : Repair.forecast j U H T K ≤ (1+Y^4)^K * P :=
    (ratio bank (mask_valid 1 H (primes_ok T)) (fun p _ => tape w.inc p) j K).trans
      (mul_le_mul_of_nonneg_left a (by positivity))
  have l : (N:ℝ) * (P-Q) ≤ (C*log X*(1+Y^4)^K/T)*(N*P) := by
    apply (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg N)).trans
    apply le_trans (b:=(N:ℝ) * (1/(T:ℝ) * (C*log X*(1+Y^4)^K) * P))
    · have one : 1 ≤ 1+Y^4 := le_add_of_nonneg_right (by positivity)
      gcongr
    exact le_of_eq (by ring)
  have slack_fee : (U.card:ℝ) * (N/(T:ℝ)*Repair.forecast j U H T K +
      Repair.slack X η * Law.cost (1+η)) ≤
      (C*log X*(1+Y^4)^K/T)*(N*P) + Repair.slack X η*(C*log X*Law.cost (1+η)) := by
    have h := mul_le_mul capU
      (add_le_add (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (N:ℝ)/T))
        (le_refl (Repair.slack X η * Law.cost (1+η))))
      (add_nonneg (mul_nonneg (by positivity) (forecast_nn ..)) (mul_nonneg sp cs)) bp
    exact h.trans_eq (by ring)
  have zz := mul_nonneg sp (mul_nonneg bp cs)
  have r := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) N)
  rw [abs_le] at g ⊢
  dsimp only [P,Q] at l slack_fee
  constructor
  · linarith only [g.1,low,l,zz]
  linarith only [g.2,u,slack_fee,r]

#print axioms finite
end
end Repair
