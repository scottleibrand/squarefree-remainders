import Rigidity.PivotBasis
namespace Rigidity
open Finset Module Submodule
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S B : Finset ℕ} {N : Fin (k-1) → ℕ}

abbrev PivotLetters (k : ℕ) := Fin (k-1) → BitColumn k × BitColumn k

def pivotVec (L : SplitRows k) (z : BitColumn k × BitColumn k) :=
  finiteRead L (liftBits z.2 - liftBits z.1)

structure PivotCode (R : CellBands F L b τ δ D S N E) where
  a : Fin (k-1) → ℕ
  letters : PivotLetters k
  bound : ∀ i, a i ≤ R.high i
  allowed : ∀ i, 0 < a i → pivotVec L (letters i) ∈ firstAxes (k-1) (R.n (R.stage (a i)))

variable (R : CellBands F L b τ δ D S N E)

def pivotWidth := (∑ i, R.high i) + 1

def pivotIndex (h : PivotCode R) :
    Fin (Fintype.card (PivotLetters k)) × (Fin (k-1) → Fin (pivotWidth R)) :=
  (Fintype.equivFin _ h.letters, fun i => ⟨R.high i - h.a i,by
    have ht := single_le_sum (f:=R.high) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold pivotWidth
    omega⟩)

theorem pivotIndex_inj : Function.Injective (pivotIndex R) := by
  rintro ⟨x,v,hx,_⟩ ⟨y,w,hy,_⟩ e
  have ev : v = w := (Fintype.equivFin _).injective (congrArg Prod.fst e)
  have ex : x = y := by
    funext i
    have h : R.high i - x i = R.high i - y i :=
      congrArg Fin.val (congrFun (congrArg Prod.snd e) i)
    have := hx i
    have := hy i
    omega
  subst y w
  rfl

instance pivotFinite : Fintype (PivotCode R) :=
  Fintype.ofInjective _ (pivotIndex_inj R)

def pivotEmbed : PivotCode R ↪
    Fin (Fintype.card (PivotLetters k)) × (Fin (k-1) → Fin (pivotWidth R)) :=
  ⟨_,pivotIndex_inj R⟩

variable {R}

def codeSpan (h : PivotCode R) (g : ℕ) : Submodule ℚ (Fin (k-1) → ℚ) :=
  span ℚ ((fun i => pivotVec L (h.letters i)) '' {i | g ≤ h.a i})

def codeSpace (h : PivotCode R) (g : ℕ) := (codeSpan h g).comap (finiteRead L)

theorem codeSpace_mono (h : PivotCode R) : Antitone (codeSpace h) := by
  intro g l e
  exact comap_mono (span_mono (Set.image_mono (show {i | l ≤ h.a i} ⊆ {i | g ≤ h.a i}
    from fun i hi => e.trans hi)))

theorem codeSpace_bounds (h : PivotCode R) {i : Fin (r+1)} {g : ℕ} (hg : g ∈ R.cells i) :
    diagonalLine k ≤ codeSpace h g ∧ codeSpace h g ≤ F.V i := by
  constructor
  · rw [← rowSpace_zero L]
    intro x hx
    have he : finiteRead L x = 0 := funext fun j => sub_eq_zero.mpr (hx j (Nat.zero_le _)).symm
    exact show finiteRead L x ∈ codeSpan h g from he.symm ▸ (codeSpan h g).zero_mem
  rw [R.spaces i,rowSpace_read]
  apply comap_mono
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨hp,he,_⟩ := R.atCell i g hg
  have hle : R.stage (h.a j) ≤ i := (R.grades hj).trans_eq he
  have hx := h.allowed j (hp.trans_le hj)
  have hm := F.growing.monotone hle
  rw [R.spaces,R.spaces,rowSpace_read,rowSpace_read] at hm
  obtain ⟨z,hz⟩ := read_onto L (pivotVec L (h.letters j))
  change pivotVec L (h.letters j) ∈ firstAxes (k-1) (R.n i)
  rw [← hz] at hx ⊢
  exact hm (show z ∈ _ from hx)

theorem codeSpace_cost (h : PivotCode R) (i : Fin (r+1)) (g : ℕ) :
    ((R.n i - gradeCount h.a g : ℕ):ℝ) ≤ rankCost F (fun _ => codeSpace h g) i := by
  have hle : finrank ℚ (codeSpan h g) ≤ gradeCount h.a g := by
    let V := univ.filter fun i => g ≤ h.a i
    have hV : {i | g ≤ h.a i} = (V : Set _) := by ext; simp [V]
    rw [codeSpan,hV,Set.image_eq_range]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_coe V)
  unfold rankCost codeSpace
  rw [R.spaces,rowSpace_read,read_rank,read_rank,firstAxes_rank (R.dimensions i)]
  exact Nat.cast_le.mpr (by omega)
end
end Rigidity
