import Rigidity.CellMarks

namespace Rigidity
open Finset Module Submodule Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S B : Finset ℕ} {N : Fin (k-1) → ℕ}

variable (R : CellBands F L b τ δ D S N E)

def emptyCode : PivotCode R where
  a _ := 0
  letters _ := (fun _ => false, fun _ => false)
  bound _ := Nat.zero_le _
  allowed _ h := (lt_irrefl _ h).elim

def representsCode (x y : GridMarks k B) (h : PivotCode R) : Prop :=
  ∃ J : Finset ↥B, LinearIndependent ℚ (fun p : ↥J => markDiff L x y p.val) ∧
    (∑ i, (h.a i:ℝ)) = (∑ p : ↥J, (R.c p.val.val : ℝ)) ∧
      ∀ p : ↥B, markDiff L x y p ∈ codeSpan h (R.c p.val)

structure PlacementPlan (B : Finset ℕ) where
  hist : GridMarks k B → GridMarks k B → PivotCode R
  valid : ∀ x y, 0 < (gradeArray R B).mass x → 0 < (gradeArray R B).mass y →
    representsCode R x y (hist x y)

variable {G : Finset ℕ → Prop} (hA : 0 ≤ R.A) (hG : ∀ B, G B → (B.card:ℝ) ≤ R.W)

def stageBatch (hA : 0 ≤ R.A) (hG : ∀ B, G B → (B.card:ℝ) ≤ R.W)
    (hb : B ⊆ S) (P : PlacementPlan R B) : HistoryBatch L (gradeMark R) G where
  A := Positions S B R.c
  X := GridMarks k B
  H := PivotCode R
  lists := relabelLaw R hb
  marks := gradeArray R B
  sample := placed
  chart a := markChart a
  transport a x := markChart_transport (μ:=gradeMark R)
    (fun i _ j _ he => by simp [gradeMark,he]) hb a x
  hist := P.hist
  q := codeRate R
  q0 h := (exp_pos _).le
  good := (B.card:ℝ) ≤ R.W
  cutoff a hg := by
    have he : B.card = (placed a).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (labelEquiv a)
    rw [he]
    exact hG _ hg
  pivot hw x y hx hy := by
    obtain ⟨J,hi,he,_⟩ := P.valid x y hx hy
    exact positions_bound R hA hb hw x y J _ hi he

include hA hG

theorem stageBatch_cover (hb : B ⊆ S) (P : PlacementPlan R B) :
    historyCover (stageBatch R hA hG hb P) (codeRate R)
      (fun u x => (flagAlphabet F).rel (codeLabel R u x)) := by
  refine ⟨Function.Embedding.refl _,fun _ => le_rfl,?_⟩
  intro a x y hx hy j
  change Positions S B R.c at a
  change GridMarks k B at x y
  change ↥(placed a) at j
  change (flagAlphabet F).rel (codeLabel R (P.hist x y) j.val) (markChart a x j) (markChart a y j)
  obtain ⟨i,rfl⟩ := (labelEquiv a).surjective j
  rw [markChart_value,markChart_value,codeLabel,stageEntry_rel]
  change liftBits (x i) - liftBits (y i) ∈ codeSpace (P.hist x y) (R.c (a.val i).val)
  rw [a.property.2 i]
  obtain ⟨_,_,_,h⟩ := P.valid x y hx hy
  have hd : markDiff L x y i = finiteRead L (liftBits (y i) - liftBits (x i)) := by
    ext j
    simp [finiteRead,markDiff]
    ring
  have ht := h i
  rw [hd] at ht
  have he : liftBits (y i) - liftBits (x i) ∈ codeSpace (P.hist x y) (R.c i.val) := ht
  simpa using (codeSpace (P.hist x y) (R.c i.val)).neg_mem he

theorem stageBatch_restrict (hs : S ⊆ ambient D) (P : ∀ B : ↥S.powerset, PlacementPlan R B.val) :
    historyDisintegration D S (baselineLaw S)
      (fun B => stageBatch R hA hG (mem_powerset.mp B.property) (P B)) := by
  intro f
  rw [history_restrict hs]
  exact position_restrict R.c (fun i h => (R.live i h).1) f

end
end Rigidity
