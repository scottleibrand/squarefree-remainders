import Rigidity.PressGibbs
import Rigidity.PressStatic

/-! Lift the common quotient to one unrestricted child without changing its
classes on the original stage. This gives a Gibbs comparison simultaneously
for full and deficient children. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable (L : SplitRows k) (V : RowSpace k) (i : Slot k)
  {μ a b : BitColumn k → ℝ}

def pressBlack (k : ℕ) : BitColumn k := fun _ => false

def pressZero (U : Finset (Slot k)) (a : BitColumn k → ℝ) :=
  blockMass a (pressLetters L U) (pressBlack k)

theorem pressLetters_eq (U : Finset (Slot k)) :
    pressLetters L U = sameCoset liftBits (pressMask L ⊤ U) := by
  funext x y
  apply propext
  simp only [pressLetters,sameCoset,pressMask,Submodule.mem_mk,Submodule.mem_top,
    true_and,splitLetter]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  change _ ↔ liftBits x _ - liftBits y _ = liftBits x _ - liftBits y _
  constructor <;> intro h <;> linarith

theorem pressLetters_equiv (U : Finset (Slot k)) : Equivalence (pressLetters L U) := by
  rw [pressLetters_eq]
  exact cosetEquiv ..

theorem pressZero_bounds (U : Finset (Slot k)) (ha : a ∈ probVectors (BitColumn k)) :
    0 ≤ pressZero L U a ∧ pressZero L U a ≤ 1 := by
  refine ⟨pressBlock_nonneg ha.1 _ _,?_⟩
  rw [←ha.2]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact ha.1 x

def pressOuter :=
  pressMask L ⊤ (pressChild L i false) ⊔ pressCommon L V univ i

theorem pressCommon_below : pressCommon L V univ i ≤ V :=
  sup_le (fun _ hx => hx.1) (fun _ hx => hx.1)

theorem pressOuter_iff {x : Fin k → ℚ} (hx : x ∈ V) :
    x ∈ pressOuter L V i ↔ x ∈ pressCommon L V univ i := by
  refine ⟨fun h => ?_,fun h => Submodule.mem_sup_right h⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  have yv : y ∈ V := by
    simpa using V.sub_mem hx (pressCommon_below L V i hz)
  exact (pressCommon L V univ i).add_mem
    (Submodule.mem_sup_left ⟨yv,fun j hj => hy.2 j (mem_inter.mp hj).2⟩) hz

theorem pressOuter_proper {n : ℕ} (hs : PressSection L n V)
    (h : pressCommon L V univ i ≠ V) :
    ¬rowSpace L n ≤ pressOuter L V i :=
  fun hu => h (le_antisymm (pressCommon_below L V i) fun _ hx =>
    (pressOuter_iff L V i hx).mp (hu (hs.upper hx)))

theorem pressOuter_left (x y : BitColumn k)
    (h : pressLetters L (pressChild L i false) x y) :
    sameCoset liftBits (pressOuter L V i) x y := by
  rw [pressLetters_eq] at h
  exact Submodule.mem_sup_left h

theorem pressOuter_info (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) :
    partitionEntropy μ (pressLetters L (pressChild L i false)) +
    partitionEntropy μ (pressLetters L (pressChild L i true)) -
    partitionEntropy μ (sameCoset liftBits (pressOuter L V i)) -
    partitionEntropy μ (joint (pressLetters L (pressChild L i false))
      (pressLetters L (pressChild L i true))) = pressMI L V μ univ i := by
  have eq : partitionEntropy μ (sameCoset liftBits (pressOuter L V i)) =
      pressEntropy μ (pressCommon L V univ i) :=
    pressEntropy_congr μ fun x hx y hy => pressOuter_iff L V i (V.sub_mem (hs x hx) (hs y hy))
  have hj : joint (pressLetters L (pressChild L i false)) (pressLetters L (pressChild L i true)) =
      pressLetters L (pressDesc L i) := by
    ext x y
    simp [joint,pressLetters,pressDesc]
    grind
  simp only [pressMI_expand,hj,univ_inter,pressEntropy_letters L _ hs,eq]

def pressReference (U : Finset (Slot k)) (μ a : BitColumn k → ℝ) : Prop :=
  a ∈ probVectors (BitColumn k) ∧
    ∀ x, μ x ≠ 0 → 0 < blockMass a (pressLetters L U) x

theorem pressSelf (U : Finset (Slot k)) (hμ : μ ∈ probVectors (BitColumn k)) :
    pressReference L U μ μ :=
  ⟨hμ,fun _ h => pressBlock_pos hμ.1 (pressLetters_equiv L U) h⟩

def pressAtom (a : BitColumn k → ℝ) :=
  blockMass a (sameCoset liftBits (pressOuter L V i)) (pressBlack k)

theorem pressLinear_common (hμ : μ ∈ probVectors (BitColumn k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (ha : pressReference L (pressChild L i false) μ a)
    (hb : pressReference L (pressChild L i true) μ b) (E : ℝ) :
    pressG E * (pressZero L (pressChild L i false) a *
      pressZero L (pressChild L i true) b / pressAtom L V i a) ≤
      (7/5) * (pressKL μ a (pressLetters L (pressChild L i false)) +
        pressKL μ b (pressLetters L (pressChild L i true)) + pressMI L V μ univ i) +
      E * pressZero L (pressDesc L i) μ := by
  have h (x) (hx : μ x ≠ 0 ∨ x = pressBlack k) : liftBits x ∈ V := by
    rcases hx with hx|rfl
    · exact hs x hx
    exact V.zero_mem
  have hp (x) (hx : μ x ≠ 0 ∨ x = pressBlack k) (y) (hy : μ y ≠ 0 ∨ y = pressBlack k)
      (e : pressLetters L (pressChild L i true) x y) :
      sameCoset liftBits (pressOuter L V i) x y := by
    rw [pressLetters_eq] at e
    have hh := V.sub_mem (h x hx) (h y hy)
    exact (pressOuter_iff L V i hh).mpr (Submodule.mem_sup_right
      ⟨hh,fun j hj => e.2 j (mem_inter.mp hj).2⟩)
  have g := pressGibbs_common hμ ha.1 hb.1 (pressLetters_equiv L _)
    (pressLetters_equiv L _) (cosetEquiv liftBits _) ha.2 hb.2
    (pressBlack k) E (pressOuter_left L V i) hp
  rw [pressOuter_info L V i hs] at g
  have hj : joint (pressLetters L (pressChild L i false)) (pressLetters L (pressChild L i true)) =
      pressLetters L (pressDesc L i) := by
    ext x y
    simp [joint,pressLetters,pressDesc]
    grind
  rw [hj] at g
  exact g


theorem pressAtom_bound (ha : a ∈ probVectors (BitColumn k)) :
    pressAtom L V i a ≤ 1 := by
  rw [←ha.2]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact ha.1 _

theorem pressLinear_scaled (hμ : μ ∈ probVectors (BitColumn k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (ha : pressReference L (pressChild L i false) μ a)
    (hb : pressReference L (pressChild L i true) μ b) {E τ : ℝ} (hE : 0 ≤ pressG E)
    (hτ : τ * pressAtom L V i a ≤ 1) :
    τ * pressG E * pressZero L (pressChild L i false) a *
      pressZero L (pressChild L i true) b ≤
      (7/5) * (pressKL μ a (pressLetters L (pressChild L i false)) +
        pressKL μ b (pressLetters L (pressChild L i true)) + pressMI L V μ univ i) +
      E * pressZero L (pressDesc L i) μ := by
  apply le_trans _ (pressLinear_common L V i hμ hs ha hb E)
  rw [mul_assoc,mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hE
  have l := (pressZero_bounds L (pressChild L i false) ha.1).1
  have r := (pressZero_bounds L (pressChild L i true) hb.1).1
  rcases l.eq_or_lt with e|e
  · rw [←e]; simp
  have hp : 0 < pressAtom L V i a :=
    e.trans_le (pressBlock_mono ha.1.1 (pressOuter_left L V i) _)
  rw [le_div_iff₀ hp,mul_right_comm]
  exact mul_le_of_le_one_left (mul_nonneg l r) hτ

end
end Rigidity
