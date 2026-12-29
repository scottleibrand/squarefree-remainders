import Rigidity.PressComparison

/-! If a child is not free, its internal differences determine its
representative bit. Otherwise we encode just one free bit or one
three-valued difference, according to the sibling status. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} (i : Slot k) {x y : BitColumn k}

def pressFree (L : SplitRows k) (i : Slot k) (d : Bool) (x : BitColumn k) :=
  pressLetters L (pressChild L i d) (pressBlack k) x

theorem pressFree_iff (d : Bool) :
    pressFree L i d x ↔ ∀ j ∈ pressChild L i d, splitLetter L j x = 0 := by
  unfold pressFree pressLetters
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have e : splitLetter L j (pressBlack k) = 0 := by simp [splitLetter,pressBlack,liftBits]
  rw [e]
  exact eq_comm

theorem pressFree_congr (e : pressLetters L (pressDesc L i) x y) (d : Bool) :
    pressFree L i d x ↔ pressFree L i d y := by
  rw [pressFree_iff,pressFree_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [e j ((pressDesc_iff _ _ _).mpr ((pressChild_mem _ _ _ _).mp hj).1)]

theorem pressChild_forced (hc : canonicalRows L)
    (e : pressLetters L (pressDesc L i) x y) {d : Bool}
    (h : ¬pressFree L i d x) :
    x (if d then L.right i else L.left i) = y (if d then L.right i else L.left i) := by
  rw [pressFree_iff] at h
  push Not at h
  obtain ⟨j,hj,ne⟩ := h
  have mem := (pressChild_mem _ _ _ _).mp hj
  have ej := e j ((pressDesc_iff _ _ _).mpr mem.1)
  have eu : x (L.left j) = y (L.left j) := by
    cases he : x (L.left j) <;> cases hg : y (L.left j) <;>
      cases hf : x (L.right j) <;> cases hh : y (L.right j) <;>
      simp [splitLetter,liftBits,he,hg,hf,hh] at ne ej ⊢ <;> linarith
  let u := if d then L.right i else L.left i
  have hu (w) (hw : w < i) : L.bit (L.left i) w = L.bit u w := by
    cases d <;> simp [u,L.off i w hw.ne]
  have eq : (liftBits x - liftBits y) u = (liftBits x - liftBits y) (L.left j) := by
    apply pressRow_eval L
    intro w hw
    have z : splitAncestor L i w := by
      rcases lt_trichotomy i w with lt|rfl|gt
      · refine ⟨lt,fun t ht => ?_⟩
        cases hw' : L.bit u w
        · have ht' : L.bit (L.left j) w = true := by simpa [hw'] using Ne.symm hw
          exact (mem.1.2 t ht).trans (hc w _ ht' t (ht.trans lt))
        exact (hu t ht).trans (hc w _ hw' t (ht.trans lt))
      · have hv : L.bit u i = d := by cases d <;> simp [u,L.first,L.second]
        exact (hw (hv.trans mem.2.symm)).elim
      exact (hw ((hu w gt).symm.trans (mem.1.2 w gt))).elim
    have ex := e w ((pressDesc_iff _ _ _).mpr z)
    unfold splitLetter at ex
    simp only [Pi.sub_apply]
    linarith
  change x u = y u
  cases h1 : x u <;> cases h2 : y u <;> simp [liftBits,eu,h1,h2] at eq ⊢


def pressCode (L : SplitRows k) (i : Slot k) (x : BitColumn k) : Fin 3 :=
  if pressFree L i false x then
    if pressFree L i true x then
      if splitLetter L i x = 0 then 0 else if splitLetter L i x = 1 then 1 else 2
    else if x (L.left i) then 1 else 0
  else if pressFree L i true x then if x (L.right i) then 1 else 0 else 0

theorem pressCode_eq (hc : canonicalRows L)
    (e : pressLetters L (pressDesc L i) x y) (he : pressCode L i x = pressCode L i y) :
    pressLetters L (pressBranch L i) x y := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  swap
  · exact e _ hj
  unfold pressCode at he
  rw [←pressFree_congr _ e false,←pressFree_congr _ e true] at he
  by_cases hf : pressFree L j false x
  · by_cases ht : pressFree L j true x
    · simp only [ite_eq_left hf,ite_eq_left ht] at he
      unfold splitLetter liftBits at he ⊢
      cases h1 : x (L.right j) <;> cases h2 : x (L.left j) <;> cases h3 : y (L.right j) <;>
        cases h4 : y (L.left j) <;> simp [h1,h2,h3,h4] at he ⊢ <;> norm_num at he
    have g : x (L.right j) = y (L.right j) := pressChild_forced _ hc e ht
    simp only [ite_eq_left hf,ite_eq_right ht] at he
    unfold splitLetter liftBits
    rw [g]
    cases h1 : x (L.left j) <;> cases h2 : y (L.left j) <;> simp [h1,h2] at he ⊢
  have g : x (L.left j) = y (L.left j) := pressChild_forced _ hc e hf
  unfold splitLetter liftBits
  rw [g]
  by_cases ht : pressFree L j true x
  · simp only [ite_eq_right hf,ite_eq_left ht] at he
    cases h1 : x (L.right j) <;> cases h2 : y (L.right j) <;> simp [h1,h2] at he ⊢
  rw [show x (L.right j) = y (L.right j) from pressChild_forced _ hc e ht]

theorem pressBranch_zero :
    pressLetters L (pressBranch L i) (pressBlack k) x ↔
      splitLetter L i x = 0 ∧ pressLetters L (pressDesc L i) (pressBlack k) x := by
  have e : splitLetter L i (pressBlack k) = 0 := by simp [splitLetter,pressBlack,liftBits]
  simp [pressLetters,pressBranch,e]
  grind

theorem pressDesc_zero :
    pressLetters L (pressDesc L i) (pressBlack k) x ↔
      pressFree L i false x ∧ pressFree L i true x := by
  simp [pressLetters,pressFree,pressDesc]
  grind

end
end Rigidity
