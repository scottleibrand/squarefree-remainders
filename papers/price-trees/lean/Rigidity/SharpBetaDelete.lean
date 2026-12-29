import Rigidity.SharpBetaDeleteChain
import Rigidity.SharpBetaDeleteSuper
import Rigidity.Recovery
import Rigidity.PressProof
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem lowerOrder.net (ho : lowerOrder L τ) (hc : canonicalRows L) (i : Fin k)
    (q : Prices k) : lowerSurplus L (lowerPrefix τ i.val) (q ∘ τ) =
      netPressure (permuteRows L τ.symm) i.val q := by
  have he : lowerImage τ (lowerPrefix τ i.val) = initialSplits i :=
    lowerImage_eq (fun _ => lowerPrefix_mem)
  have h := lowerImage_press (L:=L) (π:=τ) (p:=q ∘ τ) (A:=lowerPrefix τ i.val)
  have hq : (q ∘ τ) ∘ τ.symm = q := by ext; simp
  rw [he,hq,lowerPress_initial (ho.relabel hc)] at h
  rw [lowerSurplus,←h,netPressure]
  congr 1
  rw [←Equiv.sum_comp τ,lowerPrefix,sum_filter]
  rfl

theorem sharpSuper_dual (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (hs : sharpSuper L p) :
    ∃ τ : Equiv.Perm (Slot k), lowerOrder L τ ∧
      1 ≤ treeValue (permuteRows L τ.symm) * ∑ i, p i := by
  obtain ⟨D⟩ := sharpDeletion_exists hk hc hp hs (A:=univ) (b:=1)
    (fun _ _ _ _ => mem_univ _) (fun _ => zero_le_one) (by simp)
  have hk' : (univ : SplitSet k).card = k-1 := by simp
  let f : Slot k → Slot k := fun i => ⟨D.idx i,by
    have h := D.bound i (mem_univ _); rwa [hk'] at h⟩
  have hf : Function.Injective f := fun i j h => D.distinct i (mem_univ _) j (mem_univ _)
    (congrArg Fin.val h)
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have ho : lowerOrder L τ := fun i j h => D.parent i j h (mem_univ _)
  refine ⟨τ,ho,?_⟩
  let M := permuteRows L τ.symm
  obtain ⟨q,hq,hb,_⟩ := treeValue_attained M hk
  have h (i : ℕ) (hi : i ≤ (univ : SplitSet k).card) :
      lowerSurplus L (univ.filter (fun v => D.idx v < i)) (q ∘ τ) ≤ treeValue M := by
    rw [hk'] at hi
    let j : Fin k := ⟨i,by omega⟩
    exact (ho.net hc j q).trans_le (hb j)
  have ht := D.compare (q ∘ τ) (treeValue M) (treeValue_nonneg M hk) h
  have hs : ∑ i, q (τ i) = 1 := (Equiv.sum_comp τ q).trans hq.1.2
  simpa [priceEval,hs,M] using ht

theorem sharpSuper_beta (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (hs : sharpSuper L p) :
    1/(1 + ∑ v, p v) ≤ beta k := by
  obtain ⟨τ,ho,h⟩ := sharpSuper_dual hk hc hp hs
  let M := permuteRows L τ.symm
  have he := (optimal_tree hk (pressureUpper_proof hk) (pressure_recovery hk)).2
    (show treeEndpoint M ∈ treeEndpoint '' {T | canonicalRows T}
      from ⟨M,ho.relabel hc,rfl⟩)
  have hm := treeValue_nonneg M hk
  have hn : 0 ≤ ∑ v, p v := sum_nonneg (fun v _ => (hp.1 v).le)
  refine le_trans ?_ he
  rw [treeEndpoint,div_le_div_iff₀ (by positivity) (by positivity)]
  change 1 ≤ treeValue M * ∑ v, p v at h
  linarith

end
end Rigidity
