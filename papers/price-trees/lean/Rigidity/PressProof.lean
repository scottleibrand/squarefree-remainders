import Rigidity.PressContinuity
import Rigidity.AtomProof
import Rigidity.ForkProof

/-! Unconditional pressure upper bounds on the chronological splits of
an arbitrary charged, separating flag. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

theorem pressOptimizers_proof (k : ℕ) : pressOptimizers k := by
  intro L hc n p hp hpos C
  have hn : n.val ≤ k-1 := by omega
  obtain ⟨a,legal,best⟩ := pressBest_exists C L n.val
  obtain ⟨ref,gap⟩ := pressOpt_tangent C hpos a legal best
  have atom := pressOpt_atom (C := C) hc hn hp hpos a legal best
  obtain ⟨lower,zero⟩ := pressOpt_fork (C := C) hc hn hp hpos
    (pressLocalUpper_proved k) a legal best
  exact ⟨⟨a,legal,best,ref,gap,atom,lower,zero⟩⟩

/-- A static form for arbitrary supported binary laws, with neither
a separation nor a generation hypothesis on the stage space. -/
theorem pressStatic_proof {k : ℕ} (hk : 2 ≤ k)
    {L : SplitRows k} {n : Fin k} {V : RowSpace k} {μ : BitColumn k → ℝ} {p : Prices k}
    (hc : canonicalRows L) (hv : V ≤ rowSpace L n.val)
    (hμ : μ ∈ probVectors (BitColumn k)) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (C : PressCuts p) :
    C.bill L V μ ≤ splitPressure L n.val p :=
  pressStatic_of_optimizer hk (pressOptimizers_proof k) hc hv hμ hs hp C

theorem pressPoint_proof {k : ℕ} (hk : 2 ≤ k) : pressPoint k hk := by
  intro r F P q p hp C
  exact pressStatic_proof hk P.inside (pressLayout_le P hk q) ⟨F.nonneg q,F.total q⟩
    (fun x hx => by_contra fun h => hx (F.supported q x h)) hp C

theorem pressureUpper_proof {k : ℕ} (hk : 2 ≤ k) : pressureUpper k :=
  pressureUpper_of_point hk (pressPoint_proof hk)

end
end Rigidity
