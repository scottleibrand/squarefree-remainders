import Rigidity.ForkInputs
import Rigidity.Mirror

/-! Sampling a parent conditional on the descendant vector. Both
forced bits and all descendant differences are retained. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Slot k}
  {x y : BitColumn k} {z : ℝ} {a b : Fin 3} {μ : BitColumn k → ℝ}

def forkWeight (L : SplitRows k) (i : Slot k) (z : ℝ) (x : BitColumn k) (a : Fin 3) :=
  if pressFree L i false x ∧ pressFree L i true x then
    (if a = 0 then exp z else 1) / (2+exp z)
  else if pressFree L i false x ∨ pressFree L i true x then
    (if a = 2 then 0 else 1/2)
  else if a = 0 then 1 else 0

theorem forkWeight_nonneg (L : SplitRows k) (i : Slot k) (z : ℝ) (x : BitColumn k) (a : Fin 3) :
    0 ≤ forkWeight L i z x a := by unfold forkWeight; split_ifs <;> positivity

theorem forkWeight_total (L : SplitRows k) (i : Slot k) (z : ℝ) (x : BitColumn k) :
    ∑ a, forkWeight L i z x a = 1 := by
  unfold forkWeight
  by_cases h : pressFree L i false x ∧ pressFree L i true x
  · simp only [ite_eq_left h]
    norm_num [Fin.sum_univ_three]
    field_simp
    ring
  simp only [ite_eq_right h]
  by_cases g : pressFree L i false x ∨ pressFree L i true x <;> norm_num [g,Fin.sum_univ_three]

def forkPick (L : SplitRows k) (i : Slot k) (x : BitColumn k) (a : Fin 3) (d : Bool) :=
  if pressFree L i false x ∧ pressFree L i true x then
    if d then decide (a = 1) else decide (a = 2)
  else decide (a = 1)

def forkLift (L : SplitRows k) (i : Slot k) (u : BitColumn k × Fin 3) : BitColumn k :=
  fun w => if inBlock L i w ∧ pressFree L i (L.bit w i) u.1 then
    forkPick L i u.1 u.2 (L.bit w i) else u.1 w

theorem forkLift_diff {j : Slot k} (hj : i < j) :
    splitLetter L j (forkLift L i (x,a)) = splitLetter L j x := by
  have e := L.off j i hj.ne
  have h := block_edge (L := L) hj.le
  by_cases he : inBlock L i (L.left j) ∧ pressFree L i (L.bit (L.left j) i) x
  · have hd : splitAncestor L i j := ⟨hj,fun _ hu => (he.1 _ hu).symm⟩
    have hz := (pressFree_iff _ _).mp he.2 j ((pressChild_mem ..).mpr ⟨hd,rfl⟩)
    rw [hz]
    simp only [splitLetter,liftBits,forkLift,← e,← h,he,true_and,↓reduceIte,sub_self]
  simp only [splitLetter,liftBits,forkLift,← e,← h,he,↓reduceIte]

theorem forkLift_legal {n : ℕ} (hi : i.val < n) (hx : liftBits x ∈ rowSpace L n) :
    liftBits (forkLift L i (x,a)) ∈ rowSpace L n := by
  intro j hj
  have e := forkLift_diff (a := a) (x := x) (L := L) (j := j)
    (show i.val < j.val from lt_of_lt_of_le hi hj)
  unfold splitLetter at e
  exact (sub_eq_zero.mp (e.trans (sub_eq_zero.mpr (hx _ hj).symm))).symm

theorem forkLift_desc (L : SplitRows k) (i : Slot k) (u : BitColumn k × Fin 3) :
    pressLetters L (pressDesc L i) (forkLift L i u) u.1 :=
  fun _ hj => forkLift_diff ((pressDesc_iff ..).mp hj).1

theorem forkLift_left (L : SplitRows k) (i : Slot k) (x : BitColumn k) (a : Fin 3) :
    forkLift L i (x,a) (L.left i) =
      if pressFree L i false x then forkPick L i x a false else x (L.left i) := by
  simp [forkLift,block_left,L.first]

theorem forkLift_right (L : SplitRows k) (i : Slot k) (x : BitColumn k) (a : Fin 3) :
    forkLift L i (x,a) (L.right i) =
      if pressFree L i true x then forkPick L i x a true else x (L.right i) := by
  have h := (block_edge (L := L) (le_refl i)).mp (block_left _ _)
  simp [forkLift,h,L.second]


theorem forkLift_code (ha : 0 < forkWeight L i z x a) :
    pressCode L i (forkLift L i (x,a)) = a := by
  have he := forkLift_desc L i (x,a)
  unfold pressCode splitLetter liftBits
  rw [pressFree_congr i he false,pressFree_congr i he true,forkLift_left,forkLift_right]
  dsimp only
  by_cases h : pressFree L i false x <;> by_cases g : pressFree L i true x <;>
    fin_cases a <;> norm_num [forkWeight,forkPick,h,g] at *

theorem pressCode_congr (hc : canonicalRows L)
    (h : pressLetters L (pressBranch L i) x y) :
    pressCode L i x = pressCode L i y := by
  have hd : pressLetters L (pressDesc L i) x y := fun j hj => h j (mem_insert_of_mem hj)
  have hi := h i (mem_insert_self ..)
  unfold pressCode
  rw [← pressFree_congr i hd false,← pressFree_congr i hd true,hi]
  by_cases f : pressFree L i false x
  · by_cases g : pressFree L i true x
    · simp [f,g]
    have e : x (L.right i) = y (L.right i) := pressChild_forced i hc hd g
    unfold splitLetter liftBits at hi
    rw [e] at hi
    have he : x (L.left i) = y (L.left i) := by
      cases hx : x (L.left i) <;> cases hy : y (L.left i) <;> simp [hx,hy] at hi ⊢
      linarith
    simp [f,g,he]
  have e : x (L.left i) = y (L.left i) := pressChild_forced i hc hd f
  unfold splitLetter liftBits at hi
  rw [e] at hi
  have he : x (L.right i) = y (L.right i) := by
    cases hx : x (L.right i) <;> cases hy : y (L.right i) <;> simp [hx,hy] at hi ⊢
    linarith
  simp [f,he]

theorem forkLift_zero (_ha : 0 < forkWeight L i z x a) :
    pressLetters L (pressBranch L i) (pressBlack k) (forkLift L i (x,a)) ↔
      pressLetters L (pressDesc L i) (pressBlack k) x ∧ a = 0 := by
  have h := forkLift_desc L i (x,a)
  have he : pressLetters L (pressDesc L i) (pressBlack k) (forkLift L i (x,a)) ↔
      pressLetters L (pressDesc L i) (pressBlack k) x :=
    ⟨fun e => (pressLetters_equiv ..).trans e h,
      fun e => (pressLetters_equiv ..).trans e ((pressLetters_equiv ..).symm h)⟩
  rw [pressBranch_zero,he,pressDesc_zero]
  by_cases hh : pressFree L i false x ∧ pressFree L i true x
  · simp only [splitLetter,liftBits,forkLift_left,forkLift_right,hh.1,hh.2,
      forkPick,↓reduceIte,and_self,true_and,and_true]
    fin_cases a <;> norm_num
  simp [hh]


def forkLaw (L : SplitRows k) (i : Slot k) (z : ℝ) (μ : BitColumn k → ℝ)
    (u : BitColumn k × Fin 3) := μ u.1 * forkWeight L i z u.1 u.2

def forkResample (L : SplitRows k) (i : Slot k) (z : ℝ) (μ : BitColumn k → ℝ) :=
  finitePush (forkLift L i) (forkLaw L i z μ)

theorem forkLaw_nonneg (hμ : ∀ x, 0 ≤ μ x) (u : BitColumn k × Fin 3) :
    0 ≤ forkLaw L i z μ u := mul_nonneg (hμ _) (forkWeight_nonneg ..)

theorem forkLaw_sum (L : SplitRows k) (i : Slot k) (z : ℝ)
    (μ : BitColumn k → ℝ) (f : BitColumn k → ℝ) :
    (∑ u, forkLaw L i z μ u * f u.1) = ∑ x, μ x * f x := by
  rw [Fintype.sum_prod_type]
  simp only [forkLaw,←sum_mul,←mul_sum,forkWeight_total,mul_one]

private theorem fork_push_sum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (q : X → ℝ) :
    ∑ y, finitePush f q y = ∑ x, q x := sum_fiberwise univ f q

private theorem fork_push_event {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (q : X → ℝ)
    (P : Y → Prop) :
    (∑ x, if P (f x) then q x else 0) = ∑ y, if P y then finitePush f q y else 0 := by
  rw [← sum_fiberwise univ f (fun x => if P (f x) then q x else 0)]
  refine sum_congr rfl fun y _ => ?_
  unfold finitePush
  rw [ite_sum_zero]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.mp hu).2]

theorem forkResample_legal {n : ℕ} (hi : i.val < n) (hμ : μ ∈ splitLaws L n) :
    forkResample L i z μ ∈ splitLaws L n := by
  refine ⟨⟨fun x => sum_nonneg fun u _ => forkLaw_nonneg hμ.1.1 u,?_⟩,?_⟩
  · rw [forkResample,fork_push_sum]
    simpa [hμ.1.2] using forkLaw_sum L i z μ (fun _ => 1)
  intro x hx
  unfold forkResample
  rw [finitePush,sum_filter]
  refine sum_eq_zero fun u _ => ?_
  split
  · rename_i e
    have hz : μ u.1 = 0 := hμ.2 _ fun h => hx (e ▸ forkLift_legal hi h)
    simp [forkLaw,hz]
  rfl

theorem forkResample_desc (L : SplitRows k) (i : Slot k) (z : ℝ) (μ : BitColumn k → ℝ)
    (S : SplitSet k) (hs : S ⊆ pressDesc L i) :
    partitionEntropy (forkResample L i z μ) (pressLetters L S) =
      partitionEntropy μ (pressLetters L S) := by
  unfold forkResample
  rw [partitionEntropy_push]
  have he : (fun u v => pressLetters L S (forkLift L i u) (forkLift L i v)) =
      fun u v => pressLetters L S u.1 v.1 := by
    funext u v
    apply propext
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [forkLift_desc L i u j (hs hj),forkLift_desc L i v j (hs hj)]
  rw [he]
  have hm (u : BitColumn k × Fin 3) : blockMass (forkLaw L i z μ)
      (fun u v => pressLetters L S u.1 v.1) u = blockMass μ (pressLetters L S) u.1 := by
    simpa only [blockMass,mul_ite,mul_one,mul_zero] using
      forkLaw_sum L i z μ (fun y => if pressLetters L S u.1 y then 1 else 0)
  unfold partitionEntropy
  simp_rw [hm]
  exact congrArg Neg.neg (forkLaw_sum L i z μ (fun x => log (blockMass μ (pressLetters L S) x)))


theorem forkLaw_pos {u : BitColumn k × Fin 3} (hμ : ∀ x, 0 ≤ μ x)
    (hu : forkLaw L i z μ u ≠ 0) : 0 < μ u.1 ∧ 0 < forkWeight L i z u.1 u.2 := by
  unfold forkLaw at hu
  exact ⟨lt_of_le_of_ne (hμ _) (Ne.symm (left_ne_zero_of_mul hu)),
    lt_of_le_of_ne (forkWeight_nonneg ..) (Ne.symm (right_ne_zero_of_mul hu))⟩

def forkView (L : SplitRows k) (i : Slot k) (u v : BitColumn k × Fin 3) :=
  pressLetters L (pressDesc L i) u.1 v.1 ∧ u.2 = v.2

theorem forkView_iff (hc : canonicalRows L) (hμ : ∀ x, 0 ≤ μ x)
    (u : BitColumn k × Fin 3) (hu : forkLaw L i z μ u ≠ 0)
    (v : BitColumn k × Fin 3) (hv : forkLaw L i z μ v ≠ 0) :
    pressLetters L (pressBranch L i) (forkLift L i u) (forkLift L i v) ↔ forkView L i u v := by
  have hs := pressLetters_equiv L (pressDesc L i)
  have he : pressLetters L (pressDesc L i) (forkLift L i u) (forkLift L i v) ↔
      pressLetters L (pressDesc L i) u.1 v.1 :=
    ⟨fun h => hs.trans (hs.symm (forkLift_desc _ _ _)) (hs.trans h (forkLift_desc _ _ _)),
      fun h => hs.trans (forkLift_desc _ _ _) (hs.trans h (hs.symm (forkLift_desc _ _ _)))⟩
  have eu : pressCode L i (forkLift L i u) = u.2 := forkLift_code (forkLaw_pos hμ hu).2
  have ev : pressCode L i (forkLift L i v) = v.2 := forkLift_code (forkLaw_pos hμ hv).2
  exact ⟨fun h => ⟨he.mp (fun j hj => h j (mem_insert_of_mem hj)),
    eu.symm.trans ((pressCode_congr hc h).trans ev)⟩,
    fun h => pressCode_eq i hc (he.mpr h.1) (eu.trans (h.2.trans ev.symm))⟩

theorem forkView_mass (u : BitColumn k × Fin 3) :
    blockMass (forkLaw L i z μ) (forkView L i) u =
      blockMass μ (pressLetters L (pressDesc L i)) u.1 * forkWeight L i z u.1 u.2 := by
  rw [blockMass,Fintype.sum_prod_type,blockMass,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : pressLetters L (pressDesc L i) u.1 y
  · simp [forkView,h,forkLaw,forkWeight,← pressFree_congr i h]
  simp [forkView,h]


theorem forkWeight_log (ha : 0 < forkWeight L i z x a) :
    log (forkWeight L i z x a) =
      (if pressLetters L (pressBranch L i) (pressBlack k) (forkLift L i (x,a)) then z else 0) -
      log 2 * ((if pressFree L i false x then 1 else 0) +
               (if pressFree L i true x then 1 else 0)) +
      (if pressLetters L (pressDesc L i) (pressBlack k) x then pressD z else 0) := by
  rw [forkLift_zero ha,pressDesc_zero]
  by_cases h : pressFree L i false x <;> by_cases g : pressFree L i true x
  · simp [forkWeight,pressD,h,g]
    split_ifs <;> simp [log_div (exp_pos z).ne' (show 2+exp z ≠ 0 by positivity)] <;> ring
  · fin_cases a <;> norm_num [forkWeight,h,g] at *
    all_goals rw [one_div,log_inv]
  · fin_cases a <;> norm_num [forkWeight,h,g] at *
    all_goals rw [one_div,log_inv]
  fin_cases a <;> norm_num [forkWeight,h,g] at *

theorem forkResample_event (L : SplitRows k) (i : Slot k) (z : ℝ) (μ : BitColumn k → ℝ)
    (S : SplitSet k) :
    ∑ u, (if pressLetters L S (pressBlack k) (forkLift L i u) then forkLaw L i z μ u else 0) =
      pressZero L S (forkResample L i z μ) := by
  exact fork_push_event _ _ (pressLetters L S (pressBlack k))

end
end Rigidity
