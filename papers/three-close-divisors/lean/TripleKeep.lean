import TripleDetect
namespace TripleCount
open Finset Real TripleEntropy Function
open scoped Classical
noncomputable section

def repeats (S : Tiles) (M : ℕ → Tiles) :=
  S.biUnion fun i => (S.erase i).biUnion fun j =>
    (rows S M).filter fun x => x i = x j

def kept (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) :=
  rows S M \ (repeats S M ∪ detected S M l w)

lemma keptSpec {S : Tiles} {M : ℕ → Tiles} {l w : ℝ} {x : Sheet}
    (h : x ∈ kept S M l w) : x ∈ rows S M ∧ Set.InjOn x S ∧ Free w S (val l x) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  refine ⟨a,?_,escape a (fun c => b (mem_union_right _ c))⟩
  intro i hi j hj e
  by_contra ne
  exact b (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨j,mem_erase.mpr ⟨Ne.symm ne,hj⟩,mem_filter.mpr ⟨a,e⟩⟩⟩))

variable {S : Tiles} {M : ℕ → Tiles} {l w : ℝ} {q : ℕ → ℝ}
theorem repeatCount (p : Panel S M l w q) {r : ℝ} (hr : 0 ≤ r)
    (mass : ∀ i ∈ S, 1 ≤ r * (M i).card) :
    ((repeats S M).card:ℝ) ≤ S.card * (S.card * ((rows S M).card * r)) := by
  refine chargeFlat fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset i S))) (by positivity : 0 ≤ (rows S M).card * r))
  refine chargeFlat fun j hj => ?_
  have e := (mem_erase.mp hj).1
  refine resample _ _ i _ _ (p.pos i hi) (fun x h =>
    (rowSpec.mp (mem_filter.mp h).1).1 i hi) (fun x h z hz =>
    rowUpdate (mem_filter.mp h).1 hi hz) ?_
  intro y _
  refine le_trans ?_ (mass i hi)
  have sub : (M i).filter (fun z => update y i z ∈
      (rows S M).filter fun x => x i = x j) ⊆ {y j} := by
    intro z hz
    have a := (mem_filter.mp (mem_filter.mp hz).2).2
    simpa [update_of_ne e] using a
  exact_mod_cast (card_le_card sub).trans_eq (card_singleton _)

/-- A finite success guarantee, for any set of clock slots, without
a probability-space or additional word-count hypotheses. -/
theorem keepHalf (p : Panel S M l w q) {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (mass : ∀ i ∈ S, 1 ≤ r * (M i).card)
    (tail : ∑ j ∈ S, 3^(pref S j).card*q j ≤ exp (log (3/2)*k))
    (loss : (S.card:ℝ)^2*r + ∑ i ∈ S, q i * capped (pref S i).card k ≤ 1/2) :
    (∏ i ∈ S, ((M i).card:ℝ))/2 ≤ (kept S M l w).card := by
  let X := rows S M
  let R := repeats S M
  let D := detected S M l w
  have c : X.card ≤ (kept S M l w).card + (R.card+D.card) := by
    have sub : X ⊆ kept S M l w ∪ (R ∪ D) := by
      intro x hx
      by_cases e : x ∈ R ∪ D
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have b : (X.card:ℝ) ≤ (kept S M l w).card + ((R.card:ℝ)+D.card) := by exact_mod_cast c
  rw [←Nat.cast_prod,←rowCard]
  unfold X R D at b
  linarith only [b,repeatCount p hr mass,detectionCost p tail,
    mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg (α:=ℝ) (rows S M).card)]
end
end TripleCount
#print axioms TripleCount.keepHalf
#print axioms TripleCount.keptSpec
