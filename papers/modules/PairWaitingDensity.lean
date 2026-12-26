import PairWaiting
import FirstWeightsStatement

/-! Compare the normalization used by the two applications. Requiring
every trial to fit only changes a finite initial segment at any fixed t. -/
namespace PairWaiting
open Finset Filter PrefixStatement FirstWeightsStatement
open ShiftGap ShiftGap.Early ZeroStatement
open scoped Classical Topology
noncomputable section

lemma odds (t N : ℕ) :
    runs t 0 (2*N) = ∑ j ∈ range N, yes (actual t (2*j+1)) := by
  have eq : ((range N).filter (fun j => actual t (2*j+1))).card =
      Branch.count (2*N) (actual t) := by
    unfold Branch.count
    apply card_bij (fun j _ => 2*j+1)
    · intro j hj
      obtain ⟨le,test⟩ := mem_filter.mp hj
      have := mem_range.mp le
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,test⟩
    · intro i _ j _ e
      omega
    · intro n hn
      obtain ⟨le,test⟩ := mem_filter.mp hn
      have := mem_Ioc.mp le
      obtain ⟨i,rfl⟩ := test.1
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),test⟩,rfl⟩
  rw [run_count,← eq]
  simp only [yes,sum_boole]

lemma fits (t j : ℕ) (hj : 2^t ≤ j) :
    waiting t (2*j+1) = yes (actual t (2*j+1)) := by
  have e : (∀ i : ℕ, 0 < i → i ≤ t → 2^i < 2*j+1 → ¬Squarefree (2*j+1-2^i)) ↔
      actual t (2*j+1) := by
    constructor
    · intro h
      refine ⟨⟨j,rfl⟩,fun i lt => ?_⟩
      have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1+i ≤ t)
      exact ⟨by omega,h _ (by omega) (by omega) (by omega)⟩
    · intro h i hi it _
      have u := (h.2 (i-1) (by omega)).2
      rwa [show 1+(i-1) = i by omega] at u
  exact congrArg yes (propext e)

/-- For each fixed t, sampling just the first N odd integers gives
the same waiting probability as twice the all-integer count. -/
theorem odd_limit (t : ℕ) : Tendsto (firstN (waiting t)) atTop (𝓝 (wait t)) := by
  let g (N : ℕ) := ∑ j ∈ range N, waiting t (2*j+1)
  let c := g (2^t) - runs t 0 (2*2^t)
  have diff (N : ℕ) (h : 2^t ≤ N) : g N - runs t 0 (2*N) = c := by
    induction N,h using Nat.le_induction with
    | base => rfl
    | succ N hn ih =>
      rw [odds] at ih ⊢
      unfold g at ih ⊢
      rw [sum_range_succ,sum_range_succ,fits t N hn]
      linarith only [ih]
  have grow : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp; omega) tendsto_id
  have lim := ((density t).comp grow).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop c)
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (2^t)] with N hn
  change 2*runs t 0 (2*N) / ((2*N:ℕ):ℝ) + c/N = g N/N
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
    ← add_div,← diff N hn]
  ring

theorem identical {D : ℕ → ℝ} (h : weights D) : D = wait := by
  funext t
  exact tendsto_nhds_unique (h t).2.1 (odd_limit t)

#print axioms odd_limit
#print axioms identical
end
end PairWaiting
