import Rigidity.PositivePrices
import Rigidity.PressProof

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

/-! Fixed multiplicity, br:main and br:fixed. No uniformity in k
is asserted for the limiting probabilities in the transfer theorem. -/

theorem separation_bounds (hk : 2 ≤ k) :
    beta k ≤ separationThreshold k ∧ separationThreshold k ≤ 100 * beta k :=
  ⟨beta_le_threshold hk,threshold_le_beta_of_pressure hk (pressureUpper_proof hk)
    (pressure_recovery hk) (price_delay hk)⟩

theorem separation_comparison : separationComparison :=
  ⟨100,by norm_num,fun _ hk => separation_bounds hk⟩

theorem fixed_multiplicity (hk : 2 ≤ k) : fixedMultiplicity k :=
  fixedMultiplicity_of_pressure hk (pressureUpper_proof hk) (pressure_recovery hk)

theorem beta_max_tree (hk : 2 ≤ k) :
    IsGreatest (treeEndpoint '' {L : SplitRows k | canonicalRows L}) (beta k) :=
  optimal_tree hk (pressureUpper_proof hk) (pressure_recovery hk)

theorem strict_split_range (hk : 2 ≤ k) :
    strictSplitEndpoints k = Set.Ioo (0:ℝ) (beta k) :=
  strict_range_of_pressure hk (pressureUpper_proof hk)

theorem price_range (hk : 2 ≤ k) :
    {b | ∃ (L : SplitRows k) (w : Fin k → ℝ), canonicalRows L ∧ positiveProgram L w b} =
      Set.Icc 0 (beta k) :=
  closed_range_of_pressure hk (pressureUpper_proof hk)

theorem flag_conversion (hk : 2 ≤ k) : flagConversion k 100 :=
  conversion_of_pressure hk (pressureUpper_proof hk)

theorem strict_transfer (hk : 2 ≤ k) : strictFlagTransfer k :=
  strict_transfer_of_pressure hk (pressureUpper_proof hk)

theorem strict_flag_replacement (hk : 2 ≤ k) {r : ℕ} {F : EntropyFlag k r} {b : ℝ}
    (h : separatingStrictEntropy F b) :
    ∃ (m : ℕ) (G : EntropyFlag k m) (L : SplitRows k), prefixRows L G.V ∧ fullStrictEntropy G b := by
  apply scaled_strict_of_pressure hk (pressureUpper_proof hk)
  rw [strict_split_range hk]
  exact ⟨h.1.1,separating_lt_beta_of_pressure hk (pressureUpper_proof hk) h⟩

theorem full_strict_transfer : fullStrictTransfer := by
  intro k hk r F b h
  have hs : separatesRows (F.V (Fin.last r)) := by
    rw [h.2.2]
    intro i j hij
    refine ⟨fun u => if u = i then 1 else 0,Submodule.mem_top,?_⟩
    simp [Ne.symm hij]
  obtain ⟨m,G,L,hg,hf⟩ := strict_flag_replacement hk (F := F) (b := b) ⟨h.1,hs⟩
  exact tree_transfer hk G L hg hf

end
end Rigidity
