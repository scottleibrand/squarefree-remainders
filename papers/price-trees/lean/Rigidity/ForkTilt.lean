import Rigidity.ForkScore

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real
variable {L : SplitRows k} {p : Prices k} {C : PressCuts p} {a b : BitColumn k → ℝ}
  {i : Slot k} {n : ℕ}

def forkLocal (L : SplitRows k) (i : Slot k) (a : BitColumn k → ℝ) (z : ℝ) :=
  partitionEntropy a (pressLetters L (pressBranch L i)) -
    partitionEntropy a (pressLetters L (pressDesc L i)) + z * pressZero L (pressBranch L i) a

def forkCap (L : SplitRows k) (i : Slot k) (a : BitColumn k → ℝ) (z : ℝ) :=
  log 2 * (pressZero L (pressChild L i false) a + pressZero L (pressChild L i true) a) -
    pressD z * pressZero L (pressDesc L i) a

theorem fork_objective (C : PressCuts p) (hp : p ∈ conePrices L) (hi : 0 < p i)
    (a : BitColumn k → ℝ) (t : ℝ) :
    C.objective L (pressBranch L i) t a =
      C.score L (pressDesc L i) a + p i * forkLocal L i a (pressReward t / p i) := by
  rw [PressCuts.objective,fork_score C hp,forkLocal,mul_add,← mul_assoc (p i) (_ / _),
    mul_div_cancel₀ _ hi.ne']
  ring

theorem fork_reroll (hr : rootAttainment k) (hc : canonicalRows L)
    (C : PressCuts p) (hp : p ∈ conePrices L) (hi : 0 < p i)
    (hn : i.val < n) (ha : a ∈ splitLaws L n) (t : ℝ) :
    ∃ ν ∈ splitLaws L n, C.objective L (pressBranch L i) t ν =
      C.score L (pressDesc L i) a + p i * forkCap L i a (pressReward t / p i) := by
  obtain ⟨ν,hν,he,h⟩ := hr L hc n i hn a ha (pressReward t / p i)
  refine ⟨ν,hν,?_⟩
  have hs : C.score L (pressDesc L i) ν = C.score L (pressDesc L i) a :=
    sum_congr rfl fun _ _ => congrArg (_ * ·) (he _ inter_subset_right)
  rw [fork_objective C hp hi,hs,forkLocal,he _ Subset.rfl,h]
  rfl

theorem fork_tangent (hc : canonicalRows L) (hl : pressLocalUpper k) (ha : a ∈ probVectors _)
    {z : ℝ} (he : forkCap L i a z ≤ forkLocal L i a z) :
    pressZero L (pressBranch L i) a = pressR z * pressZero L (pressDesc L i) a := by
  let f := fun x => x * pressZero L (pressBranch L i) a + pressD x * pressZero L (pressDesc L i) a
  have hm : IsLocalMax f z := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h := hl L hc a ha i x
    unfold forkCap forkLocal at he
    change f x ≤ f z
    unfold f
    linarith only [h,he]
  have e := hasDerivAt_id' z
  have t := ((e.exp.const_add 2).log (by dsimp; positivity)).const_sub (2 * log 2)
  have ht := hm.hasDerivAt_eq_zero ((e.mul_const _).add (t.mul_const _))
  simp only [one_mul,mul_one,neg_mul] at ht
  unfold pressR
  linarith

theorem fork_piece (L : SplitRows k) (i : Slot k) : pressPiece L (pressBranch L i) :=
  ⟨i.val,L.left i,(pressFork L i (L.left i) (by simp [pressBelow])).symm⟩

theorem fork_floor (hp : p ∈ conePrices L) {t : ℝ} (ht : 0 ≤ t) (h : (7/5)*t ≤ p i) :
    pressFloor p (pressBranch L i) t := by
  refine ⟨ht,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|he
  · exact h
  linarith [hp.2 i j ((pressDesc_iff ..).mp he)]

theorem splice_attain (hr : rootAttainment k) (hc : canonicalRows L)
    (C : PressCuts p) (hp : p ∈ conePrices L) (hi : 0 < p i)
    (hn : i.val < n) (ha : a ∈ splitLaws L n) (hb : b ∈ splitLaws L n) (t : ℝ) :
    ∃ ν ∈ splitLaws L n, C.objective L (pressBranch L i) t ν =
      C.objective L (pressChild L i false) (p i) a +
      C.objective L (pressChild L i true) (p i) b -
      p i * pressD (pressReward t / p i) *
        pressZero L (pressChild L i false) a * pressZero L (pressChild L i true) b := by
  obtain ⟨ν,hν,e⟩ := fork_reroll hr hc C hp hi hn (splice_valid hn ha hb) t
  obtain ⟨hl,hb',hd⟩ := splice_status L i ha.1 hb.1
  refine ⟨ν,hν,?_⟩
  rw [e,splice_score C L i ha.1 hb.1,forkCap,hl,hb',hd]
  unfold PressCuts.objective pressReward
  ring

theorem forkBound (C : PressCuts p) (L : SplitRows k) (i : Slot k)
    (ha : a ∈ probVectors _) (z : ℝ) :
    C.score L (pressDesc L i) a + p i * forkCap L i a z ≤
      C.objective L (pressChild L i false) (p i) a +
      C.objective L (pressChild L i true) (p i) a -
      p i * pressD z * pressZero L (pressDesc L i) a := by
  unfold PressCuts.objective pressReward forkCap
  linarith only [fork_score_sub C L i ha]

end
end Rigidity
