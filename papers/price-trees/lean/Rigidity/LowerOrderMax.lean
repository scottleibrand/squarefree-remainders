import Rigidity.LowerOrderInitial
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerCone.normal (hp : lowerCone L p) (hk : 2 ≤ k) :
    ∃ t : ℝ, 0 < t ∧ (fun i => t*p i) ∈ conePrices L := by
  have hh : 0 < ∑ i, p i :=
    sum_pos (fun i _ => hp.1 i) ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨_,inv_pos.mpr hh,⟨fun i => mul_nonneg (inv_nonneg.mpr hh.le) (hp.1 i).le,
    (mul_sum ..).symm.trans (inv_mul_cancel₀ hh.ne')⟩,fun i j he => ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp.2 _ _ he) (inv_nonneg.mpr hh.le)

theorem lowerOrder.cone (h : lowerOrder L π) (hc : canonicalRows L) (hp : lowerCone L p) :
    lowerCone (permuteRows L π.symm) (p ∘ π.symm) := by
  refine ⟨fun i => hp.1 _,fun i j hij => ?_⟩
  obtain ⟨u,rfl⟩ := π.surjective i
  obtain ⟨v,rfl⟩ := π.surjective j
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hp.2 u v ((h.ancestor hc).mp hij)

theorem lowerOrder.image_ideal (h : lowerOrder L π) (hc : canonicalRows L) (ha : lowerIdeal L A) :
    lowerIdeal (permuteRows L π.symm) (lowerImage π A) := by
  intro i j he hj
  obtain ⟨u,rfl⟩ := π.surjective i
  obtain ⟨v,rfl⟩ := π.surjective j
  exact lowerImage_mem.mpr (ha _ _ ((h.ancestor hc).mp he) (lowerImage_mem.mp hj))

theorem lowerOrder.image_free (h : lowerOrder L π) (hc : canonicalRows L) (b : Bool)
    (x : BitColumn k) :
    childFree (permuteRows L π.symm) (lowerImage π A) (π v) b x ↔ childFree L A v b x := by
  constructor
  · intro hh j hj he ht
    simpa [splitLetter,permuteRows] using hh (π j) (lowerImage_mem.mpr hj)
      ((h.ancestor hc).mpr he) (by simpa [permuteRows] using ht)
  intro hh j hj he ht
  obtain ⟨u,rfl⟩ := π.surjective j
  simpa [splitLetter,permuteRows] using hh u (lowerImage_mem.mp hj)
    ((h.ancestor hc).mp he) (by simpa [permuteRows] using ht)

theorem lowerImage_atoms (τ : Equiv.Perm (Slot k)) (x : BitColumn k) :
    retainedAtoms (permuteRows L π.symm) (π.symm.trans τ) q (lowerImage π A) (π v) x =
      retainedAtoms L τ q A v x := by
  have h : keptHistory (permuteRows L π.symm) (π.symm.trans τ) (lowerImage π A) (π v) =
       keptHistory L τ A v := by funext x y; exact propext (lowerImage_history ..)
  have hc : letterCode (permuteRows L π.symm) (π v) = letterCode L v := by
    have he : π.symm (π v) = v := π.symm_apply_apply _
    change letterCode L (π.symm (π v)) = _
    rw [he]
  rw [retainedAtoms,retainedAtoms,h,hc]

theorem lowerIdeal.legal {i : Fin k} (ha : lowerIdeal L A) (hs : A ⊆ initialSplits i) :
    legalSplits L i A := ⟨hs,fun _ _ he => ha _ _ he.1⟩

theorem lowerOrderMax_proof : lowerOrderMax := by
  intro k hk L hc p hp A ha τ ht
  obtain ⟨π,hπ,hA⟩ := ha.prefix
  have hcard : A.card ≤ k-1 := by simpa using card_le_univ A
  let i : Fin k := ⟨A.card, by omega⟩
  let M := permuteRows L π.symm
  let r := p ∘ π.symm
  let σ := π.symm.trans τ
  have he : lowerImage π A = initialSplits i := lowerImage_eq hA
  have hm : canonicalRows M := hπ.relabel hc
  have hs (u v) (h : r u < r v) : σ u < σ v := ht _ _ h
  obtain ⟨q,hq,eq⟩ := lowerOrder_initial (L:=M) (i:=i) r hs
  refine ⟨q,hq.1,?_,?_,?_⟩
  · intro x hx
    apply hq.2
    contrapose! hx
    have h₁ := (lowerOrder_support (L:=M) (i:=i) (x:=x)).mpr hx
    rw [←he] at h₁
    intro j hj
    simpa [M,splitLetter,permuteRows] using h₁ (π j) (mt lowerImage_mem.mp hj)
  · rw [← lowerImage_press (π:=π),←lowerImage_price (π:=π),he,lowerPress_initial hm,
      retainedScore_initial]
    exact eq.symm
  intro B hb hb' v hv x hx
  have hb'': legalSplits M i (lowerImage π B) :=
    (hπ.image_ideal hc hb').legal (by rw [←he];exact Finset.image_mono _ hb)
  obtain ⟨t,ht',htc⟩ := (hπ.cone hc hp).normal hk
  have hs' (u v) (h : t*r u < t*r v) : σ u < σ v :=
    hs _ _ ((mul_lt_mul_iff_right₀ ht').mp h)
  have eq' : priceEval (fun u => t*r u) (splitGradient M i.val σ q) =
      splitPressure M i.val (fun u => t*r u) := by
    rw [pressure_homogeneous M i.val (p:=r) ht'.le (fun _ => rfl),← eq]
    simp [priceEval,mul_sum,mul_assoc]
  have hw := optimalBranches_proof k M hm (fun u => t*r u) htc
    (fun u => mul_pos ht' (hp.1 _)) i σ hs' q hq eq' _ hb'' (π v) (lowerImage_mem.mpr hv) x hx
  unfold M σ at hw
  rw [hπ.image_free hc,hπ.image_free hc,lowerImage_atoms] at hw
  exact hw


end
end Rigidity
