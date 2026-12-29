import Rigidity.SharpBetaDual
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem sharpSeries_minimum (hk : 2 ≤ k) (hc : canonicalRows L) :
    ∃ (τ : Equiv.Perm (Slot k)) (p : Prices k), SharpSeries L τ p ∧
      ∀ (σ : Equiv.Perm (Slot k)) (r : Prices k), SharpSeries L σ r → ∑ v, p v ≤ ∑ v, r v := by
  let S := univ.filter (lowerOrder L)
  have hs : S.Nonempty :=
    ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ _ h => h.1⟩⟩
  have h (σ) (hσ : σ ∈ S) := sharpSeries_exists hk hc (mem_filter.mp hσ).2
  let f (σ : Equiv.Perm (Slot k)) := if hσ : σ ∈ S then (h σ hσ).choose else (0 : Prices k)
  have hf (σ) (hσ : σ ∈ S) : SharpSeries L σ (f σ) := by
    simp only [f,dite_eq_left hσ]
    exact (h σ hσ).choose_spec
  obtain ⟨τ,hτ,hmin⟩ := S.exists_min_image (fun σ => ∑ v, f σ v) hs
  refine ⟨τ,f τ,hf τ hτ,fun σ r hr => ?_⟩
  have hσ : σ ∈ S := mem_filter.mpr ⟨mem_univ _,hr.chronology⟩
  have he : f σ = r := by
    ext v
    exact hr.agree hk hc (hf σ hσ).cone le_rfl (hf σ hσ).stage v (by simp)
  exact (hmin σ hσ).trans_eq (by rw [he])


theorem sharpSeries_super_min (hk : 2 ≤ k) (hc : canonicalRows L) :
    ∃ τ p, SharpSeries L τ p ∧ lowerCone L p ∧ sharpSuper L p ∧
      ∀ q, lowerCone L q → sharpSuper L q → ∑ v, p v ≤ ∑ v, q v := by
  obtain ⟨τ,p,hp,hm⟩ := sharpSeries_minimum hk hc
  refine ⟨τ,p,hp,hp.cone,hp.super hk hc,fun q hq hs => ?_⟩
  obtain ⟨σ,r,hr,he⟩ := sharpSeries_dominates hk hc hq hs
  exact (hm σ r hr).trans he

theorem sharpBetaMinimum (hk : 2 ≤ k) :
    ∃ (L : SplitRows k) (p : Prices k), canonicalRows L ∧ SharpSeries L 1 p ∧
      beta k = 1 / (1 + ∑ v, p v) ∧
      ∀ M : SplitRows k, canonicalRows M → ∀ q, lowerCone M q → sharpSuper M q →
        ∑ v, p v ≤ ∑ v, q v := by
  obtain ⟨L,hL,he⟩ := (optimal_tree hk (pressureUpper_proof hk) (pressure_recovery hk)).1
  have hc : canonicalRows L := hL
  obtain ⟨p,hp⟩ := sharpSeries_exists hk hc (show lowerOrder L 1 from fun _ _ h => h.1)
  have hu : beta k ≤ 1 / (1 + ∑ v, p v) := he ▸ (show treeEndpoint L ≤ _ from hp.compare hk hc)
  refine ⟨L,p,hc,hp,le_antisymm hu (sharpSuper_beta hk hc hp.cone (hp.super hk hc)),?_⟩
  intro M hm q hq hs
  have h₁ : 0 ≤ ∑ v, p v := sum_nonneg (fun i _ => (hp.cone.1 i).le)
  have h₂ : 0 ≤ ∑ v, q v := sum_nonneg (fun i _ => (hq.1 i).le)
  have h := (sharpSuper_beta hk hm hq hs).trans hu
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith


end
end Rigidity
