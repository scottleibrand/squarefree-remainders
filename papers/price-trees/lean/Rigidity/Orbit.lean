import Rigidity.Mirror

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {L : SplitRows k} {A : SplitSet k} {π : Equiv.Perm (Slot k)}

def orbitRules (L : SplitRows k) (A : SplitSet k) (π : Equiv.Perm (Slot k))
    (e : Equiv.Perm (BitColumn k)) : Prop :=
  (∀ x, supportedBits L A x → supportedBits L A (e x)) ∧
  ∀ n x y, tailObservation L π n (e x) (e y) ↔ tailObservation L π n x y

abbrev MirrorOrbit (L : SplitRows k) (A : SplitSet k) (π : Equiv.Perm (Slot k)) :=
  {e // orbitRules L A π e}

theorem orbit_nonempty (L : SplitRows k) (A : SplitSet k) (π : Equiv.Perm (Slot k)) :
    Nonempty (MirrorOrbit L A π) := ⟨1,fun _ => id,fun _ _ _ => Iff.rfl⟩

def orbitFlip (hc : canonicalRows L) {i : Fin k} (ha : legalSplits L i A)
    (ho : ∀ j u, splitAncestor L j u → π j < π u) {v : Slot k} (hv : v ∈ A)
    (e : MirrorOrbit L A π) : MirrorOrbit L A π :=
  ⟨e.val.trans (mirror_twice L v).toPerm,
    fun x hx => mirror_support ha hv (e.property.1 x hx),fun n x y =>
    Iff.trans ⟨fun h => by
      simpa only [Equiv.trans_apply, Function.Involutive.coe_toPerm, (mirror_twice L v) _]
        using mirror_tail hc v π ho n h,
      fun h => mirror_tail hc v π ho n h⟩ (e.property.2 n x y)⟩

theorem pushed_prob {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) {q : X → ℝ}
    (hq : q ∈ probVectors X) : finitePush f q ∈ probVectors Y := by
  exact ⟨fun y => sum_nonneg fun x _ => hq.1 x,(sum_fiberwise univ f q).trans hq.2⟩

theorem mixed_prob {I X : Type} [Fintype I] [Fintype X] {w : I → ℝ}
    (hw : w ∈ probVectors I) {q : I → X → ℝ} (hq : ∀ i, q i ∈ probVectors X) :
    mixLaw w q ∈ probVectors X := by
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hq i).1 x),?_⟩
  unfold mixLaw
  rw [sum_comm]
  simp only [← mul_sum,fun i => (hq i).2,mul_one,hw.2]

def orbitLaw (L : SplitRows k) (A : SplitSet k) (π : Equiv.Perm (Slot k))
    (q : BitColumn k → ℝ) :=
  mixLaw (fun _ : MirrorOrbit L A π => (Fintype.card (MirrorOrbit L A π) : ℝ)⁻¹)
    (fun e => finitePush (e.val ∘ retainedBits L A) q)

theorem orbit_invariant (hc : canonicalRows L) {i : Fin k} (ha : legalSplits L i A)
    (ho : ∀ j u, splitAncestor L j u → π j < π u) (q : BitColumn k → ℝ)
    {v : Slot k} (hv : v ∈ A) (x : BitColumn k) :
    orbitLaw L A π q (mirror L v x) = orbitLaw L A π q x := by
  have hi : Function.Involutive (orbitFlip hc ha ho hv) := by
    intro e
    apply Subtype.ext
    apply Equiv.ext
    intro y
    exact mirror_twice L v (e.val y)
  unfold orbitLaw mixLaw
  refine Fintype.sum_equiv hi.toPerm _ _ fun e => ?_
  congr 1
  simp only [finitePush,sum_filter,Function.comp_apply]
  refine sum_congr rfl fun y _ => ?_
  have he : e.val (retainedBits L A y) = mirror L v x ↔
      (orbitFlip hc ha ho hv e).val (retainedBits L A y) = x :=
    ⟨fun h => (congrArg (mirror L v) h).trans (mirror_twice L v x),
      fun h => ((mirror_twice L v _).symm.trans (congrArg (mirror L v) h))⟩
  simp only [Function.Involutive.coe_toPerm,he]
  congr 1

def sees (L : SplitRows k) (S : SplitSet k) (x y : BitColumn k) :=
  ∀ i ∈ S, splitLetter L i x = splitLetter L i y

theorem sees_equiv (L : SplitRows k) (S : SplitSet k) : Equivalence (sees L S) :=
  ⟨fun _ _ _ => rfl,fun h i e => (h i e).symm,fun h g i e => (h i e).trans (g i e)⟩

def obsH (L : SplitRows k) (q : BitColumn k → ℝ) (S : SplitSet k) :=
  partitionEntropy q (sees L S)

def orbitWeight (L : SplitRows k) (A : SplitSet k) (π : Equiv.Perm (Slot k)) :=
  fun _ : MirrorOrbit L A π => (Fintype.card (MirrorOrbit L A π) : ℝ)⁻¹

theorem orbitWeight_prob : orbitWeight L A π ∈ probVectors (MirrorOrbit L A π) := by
  have : Nonempty (MirrorOrbit L A π) := orbit_nonempty L A π
  exact ⟨fun _ => by unfold orbitWeight; positivity,by
    simp [orbitWeight, nsmul_eq_mul]⟩

theorem tail_equiv (L : SplitRows k) (π : Equiv.Perm (Slot k)) (n : ℕ) :
    Equivalence (tailObservation L π n) :=
  ⟨fun _ _ _ => rfl,fun h i e => (h i e).symm,fun h g i e => (h i e).trans (g i e)⟩

theorem orbit_tail {i : Fin k} (hc : canonicalRows L) (ha : legalSplits L i A)
    {q : BitColumn k → ℝ} (hq : q ∈ probVectors (BitColumn k)) (π : Equiv.Perm (Slot k))
    (v : Slot k) (hv : v ∈ A) :
    retainedScore L π q A v ≤
      partitionEntropy (orbitLaw L A π q) (tailObservation L π (π v).val) -
      partitionEntropy (orbitLaw L A π q) (tailObservation L π ((π v).val+1)) := by
  let f := fun e : MirrorOrbit L A π => finitePush (e.val ∘ retainedBits L A) q
  have hf (e) : f e ∈ probVectors _ := pushed_prob _ hq
  refine le_trans ?_ (conditional_mix (orbitWeight L A π) orbitWeight_prob.1 f
    (fun e => (hf e).1) (fun e => (hf e).2) _ _ (tail_equiv ..) (tail_equiv ..)
      (fun _ _ h j hj => h j (by omega)))
  have he (e : MirrorOrbit L A π) (n : ℕ) :
      partitionEntropy (f e) (tailObservation L π n) =
      partitionEntropy q (fun x y => ∀ j ∈ A, n ≤ (π j).val → splitLetter L j x = splitLetter L j y) := by
    unfold f
    rw [partitionEntropy_push]
    congr 1
    funext x y
    simp only [Function.comp_apply,e.property.2]
    simp only [tailObservation,retainedBits_eq hc ha]
    exact propext ⟨fun h j hj hn => by simpa [hj] using h j hn,fun h j hn => by
      by_cases hj : j ∈ A
      · simpa [hj] using h j hj hn
      simp [hj]⟩
  suffices h : ∀ e, partitionEntropy (f e) (tailObservation L π (π v).val) -
      partitionEntropy (f e) (tailObservation L π ((π v).val+1)) = retainedScore L π q A v by
    simp only [h,← sum_mul,orbitWeight_prob.2,one_mul,le_refl]
  intro e
  rw [he,he]
  simp only [retainedScore,hv,↓reduceIte]
  apply congrArg (fun x => x - partitionEntropy q (fun x y => ∀ j ∈ A,
    π v < π j → splitLetter L j x = splitLetter L j y))
  congr 1
  funext x y
  exact propext ⟨fun h => ⟨h v hv le_rfl,fun j hj hlt => h j hj hlt.le⟩,fun h j hj hle => by
    rcases (show π v ≤ π j from hle).eq_or_lt with heq|hlt
    · obtain rfl := π.injective heq
      exact h.1
    exact h.2 j hj hlt⟩

end
end Rigidity
