import ProbeSides

/-! The two strips cost O(K) copies of the same probability, even at the
upper end where the moving shift has the opposite sign. -/
namespace Probe
open Finset Filter Real
open TowellAllStatement (pool)
open TowellStatement (sample observed)
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}
open PowerStatement (U H few)
open ProbeStatement (fails)
open CutoffStatement (misses)
open ExceptionQuestion (exceptional)

lemma band_mono {P Q : ℕ → Prop} (l : ∀ n ∈ Ioc (2^L) (2^(L+1)), P n → Q n) :
    band P L ≤ band Q L := by
  refine Nat.cast_le.mpr (card_le_card fun n m => ?_)
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,l n a b⟩

def price (C β : ℝ) (X W K : ℕ) :=
  2^K * band (blocked (powers W)) W + ((2:ℝ)^K+1)*(C*(X:ℝ)^β)

lemma collect (h : governs C β X) (cp : 0 < C) (wp : 1 ≤ W)
    (top : 2^(W+K+1) ≤ X) :
    band fails (W+K) ≤ band (misses K K) (W+K) + 2*K*price C β X W K := by
  have pr : ∀ p ∈ pool X, Nat.Prime p ∧ 2 < p :=
    fun _ m => (TowellComparison.pool_mem.mp m).2
  have nn : 0 ≤ price C β X W K := by
    have z := band_nn (blocked (powers W)) W
    unfold price
    positivity
  let l := fun n => ∃ k ∈ Icc 1 K, blocked (lower W k) n
  let u := fun n => ∃ k ∈ Ico W (W+K-1), blocked (upper W k) n
  let P := fun n => misses K K n ∨ l n ∨ u n
  have first : band fails (W+K) ≤ band P (W+K) :=
    band_mono (fun _ m z => alternatives m z)
  have hl : band l (W+K) ≤ K*price C β X W K := by
    refine union_cost _ (Icc 1 K) (fun k => blocked (lower W k)) nn (by simp) ?_
    intro k m
    obtain ⟨a,b⟩ := mem_Icc.mp m
    exact compare h wp top (low_ok a b) (low_risk pr W k)
  have hu : band u (W+K) ≤ K*price C β X W K := by
    refine union_cost _ (Ico W (W+K-1)) (fun k => blocked (upper W k)) nn
      (by rw [Nat.card_Ico];omega) ?_
    intro k m
    obtain ⟨a,b⟩ := mem_Ico.mp m
    exact compare h wp top (high_ok a (by omega)) (high_risk pr (by omega))
  exact first.trans ((either_cost (W+K) _ (fun n => l n ∨ u n)).trans
    (add_le_add (le_refl _) ((either_cost _ l u).trans
      ((add_le_add hl hu).trans_eq (by ring)))))

lemma center (mid : few (misses K K)) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ,
      band (misses K K) (W+K) ≤ C*((2:ℝ)^W)^(28/43+ε) := by
  let β := (28:ℝ)/43+ε
  have a : 0 < β-423/709 := by unfold β;linarith only [ep]
  obtain ⟨C,cp,bound⟩ := mid _ a
  refine ⟨C*((2:ℝ)^(K+1))^β,by positivity,fun W => ?_⟩
  have z := bound (2^(W+K+1)) (by positivity)
  rw [add_sub_cancel, Nat.cast_pow,Nat.cast_ofNat,show W+K+1 = K+1+W by omega,
    pow_add (2:ℝ),Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at z
  have sub : Ioc (2^(W+K)) (2^(W+K+1)) ⊆ Ioc 0 (2^(W+K+1):ℕ) :=
    Ioc_subset_Ioc_left (Nat.zero_le _)
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter (misses K K) sub))) ?_
  rwa [show W+K+1 = K+1+W by omega]

#print axioms collect
#print axioms center

end
end Probe
