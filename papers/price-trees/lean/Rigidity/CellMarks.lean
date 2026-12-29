import Rigidity.PivotCode
import Rigidity.PositionBox
import Rigidity.PositionLaw
import Rigidity.PositionPivot

namespace Rigidity
open Finset Module Submodule Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S B : Finset ℕ} {N : Fin (k-1) → ℕ}

abbrev RelationTable (k r : ℕ) :=
  Fin (r+1) × {R : BitColumn k → BitColumn k → Prop // Equivalence R}

def flagAlphabet (F : EntropyFlag k r) : CellAlphabet k where
  size := Fintype.card (RelationTable k r)
  law i := let j := ((Fintype.equivFin (RelationTable k r)).symm i).1
           ⟨F.law j,F.nonneg j,F.total j⟩
  rel i := ((Fintype.equivFin (RelationTable k r)).symm i).2.val
  eqv i := ((Fintype.equivFin (RelationTable k r)).symm i).2.property

def stageEntry (F : EntropyFlag k r) (i : Fin (r+1)) (U : RowSpace k) : Fin (flagAlphabet F).size :=
  Fintype.equivFin (RelationTable k r)
    (i,⟨fun s t => liftBits s - liftBits t ∈ U, by
      refine ⟨fun x => by simp,fun h => ?_,fun h e => ?_⟩
      · simpa using U.neg_mem h
      · simpa using U.add_mem h e⟩)

theorem stageEntry_law (F : EntropyFlag k r) (i : Fin (r+1)) (U : RowSpace k) :
    ((flagAlphabet F).law (stageEntry F i U)).mass = F.law i := by
  simp [flagAlphabet,stageEntry]

theorem stageEntry_rel (F : EntropyFlag k r) (i : Fin (r+1)) (U : RowSpace k) :
    (flagAlphabet F).rel (stageEntry F i U) = (fun s t => liftBits s - liftBits t ∈ U) := by
  simp [flagAlphabet,stageEntry]

variable (R : CellBands F L b τ δ D S N E)

def gradeMark : GridMarkLaw k where
  mass n := F.law (R.stage (R.c n))
  nonneg n := F.nonneg (R.stage (R.c n))
  total n := F.total (R.stage (R.c n))

def codeLabel (h : PivotCode R) (n : ℕ) :=
  stageEntry F (R.stage (R.c n)) (codeSpace h (R.c n))

def codeTime (h : PivotCode R) := ∑ i, (h.a i:ℝ)
def codeRate (h : PivotCode R) := exp ((↑(k-1 : ℕ):ℝ)*R.A - codeTime R h)

theorem gradeMark_good (hs : S ⊆ ambient D) (hδ : 0 < δ) (hn : ∀ i, 0 < N i) :
    ∃ G : Finset ℕ → Prop, logProb D (fun X => ¬ G (X ∩ S)) ≤ δ/2 ∧
      (∀ B ⊆ S, G B → ∀ x ∈ markedSupport L (gradeMark R) B, boundedBox N x) ∧
      ∀ B, G B → (B.card:ℝ) ≤ R.W := by
  apply position_box L hs N (fun i => exp (R.high i)) hδ R.hW hn (fun _ => exp_pos _ |>.le)
    R.scale R.count
  intro i x hx z hz hy
  have hv : liftBits z ∈ F.V (R.stage (R.c x)) :=
    of_not_not (fun h => hz (F.supported _ _ h))
  rw [R.spaces] at hv
  have hni : R.n (R.stage (R.c x)) ≤ i.val := by
    apply le_of_not_gt
    intro hi
    have he := (R.atCell _ _ (R.live _ hx).2.2).2.2 i |>.mp hi
    exact hy.not_ge ((R.upper x hx).trans (exp_le_exp.mpr (Nat.cast_le.mpr he)))
  have eq := hv i hni
  cases e1 : z (L.left i) <;> cases e2 : z (L.right i) <;> simp [e1,e2,liftBits] at *

def gradeArray (B : Finset ℕ) : HistoryLaw (GridMarks k B) where
  mass := markWeight (gradeMark R) B
  nonneg x := prod_nonneg fun i _ => (gradeMark R).nonneg _ _
  total := by
    unfold markWeight GridMarks
    rw [← Fintype.prod_sum (fun i : ↥B => (gradeMark R).mass i.val)]
    simp [(gradeMark R).total]

def baselineLaw (S : Finset ℕ) : HistoryLaw ↥(S.powerset) where
  mass B := atomWeight S B.val
  nonneg B := by
    unfold atomWeight
    refine mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun i _ => ?_)
    cases i
    · norm_num
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by norm_cast; omega) |>.trans (by simp))
  total := by
    rw [← atomWeight_total S]
    exact sum_attach S.powerset (atomWeight S)

def relabelLaw (hb : B ⊆ S) : HistoryLaw (Positions S B R.c) where
  mass a := positionWeight a
  nonneg := position_nonneg
  total := position_total (fun i hi => (R.live i hi).1) hb

theorem gradeArray_live {x : GridMarks k B} (hx : 0 < (gradeArray R B).mass x) (p : ↥B) :
    liftBits (x p) ∈ F.V (R.stage (R.c p.val)) := by
  have he : ∏ q : ↥B, (gradeMark R).mass q.val (x q) ≠ 0 := hx.ne'
  exact of_not_not fun h => (prod_ne_zero_iff.mp he p (mem_univ _)) (F.supported _ _ h)

theorem positions_bound (hA : 0 ≤ R.A) (hb : B ⊆ S) (hw : (B.card:ℝ) ≤ R.W)
    (x y : GridMarks k B) (J : Finset ↥B) (h : PivotCode R)
    (hi : LinearIndependent ℚ (fun p : ↥J => markDiff L x y p.val))
    (he : (∑ i, (h.a i:ℝ)) = ∑ p : ↥J, (R.c p.val.val:ℝ)) :
    pivotControl (relabelLaw R hb) (fun a =>
      markedVector L (placed a) (markChart a y) = markedVector L (placed a) (markChart a x))
        (codeRate R h) := by
  have hd : Fintype.card ↥J ≤ k-1 := by simpa using hi.fintype_card_le_finrank
  have hh : (∏ p : ↥J, R.K / R.M (R.c p.val.val)) ≤ codeRate R h := by
    refine le_trans (prod_le_prod₀ (fun p _ => div_nonneg R.hK.le
      (R.size _ (hb p.val.property)).1.le) (fun p _ => R.rate _ (hb p.val.property))) ?_
    rw [← exp_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← he]
    exact exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hd) hA) le_rfl)
  have ht := position_pivot (relabelLaw R hb) (fun _ => rfl)
    (fun i h => (R.live i h).1) hb (markDiff L x y)
    (fun a => markedVector L (placed a) (markChart a y) =
      markedVector L (placed a) (markChart a x))
    (fun a => markedVector_collision L a x y) J hi R.K R.hK.le R.compare R.M
    (fun i h => (R.size i h).1) (fun i h =>
      (add_le_add hw le_rfl).trans (R.size i h).2)
  obtain ⟨O,out,M,K,h1,h2,h3,h4,h5⟩ := ht
  exact ⟨O,out,M,K,h1,h2,h3.trans hh,h4,h5⟩
end
end Rigidity
