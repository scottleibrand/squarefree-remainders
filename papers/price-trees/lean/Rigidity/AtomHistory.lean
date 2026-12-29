import Rigidity.AtomCorners

/-! A history consists of the previously observed (more expensive)
differences and the support constraints of the current stage. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {U : SplitSet k} {τ : Equiv.Perm (Slot k)}
  {x y : BitColumn k} {d : ℕ} {v : Slot k}

def atomHistory (L : SplitRows k) (n : ℕ) (U : SplitSet k) (τ : Equiv.Perm (Slot k))
    (d : ℕ) (x : BitColumn k) : Set (BitColumn k) :=
  {y | liftBits y ∈ rowSpace L n ∧
    ∀ j ∈ U, d ≤ (τ j).val → splitLetter L j x = splitLetter L j y}

theorem atomHistory_closed : atomClosed (atomHistory L n U τ d x) := by
  intro i hi b y hy
  constructor
  · intro j hj
    have he := atomAlter_edge (a := L.left j) (b := L.right j)
      (fun _ hu _ hv => by rw [hu.1 j hj,hv.1 j hj,sub_self,sub_self]) hi hy b
    rw [hy.1 j hj,sub_self] at he
    exact (sub_eq_zero.mp he).symm
  intro j hj hd
  have he := atomAlter_edge (a := L.left j) (b := L.right j)
    (fun _ hu _ hv => (hu.2 _ hj hd).symm.trans (hv.2 _ hj hd)) hi hy b
  exact (hy.2 _ hj hd).trans he.symm

def atomLetter (L : SplitRows k) (v : Slot k) (a : Fin 3) (y : BitColumn k) := letterCode L v y = a

theorem atom_zero_letter :
    atomLetter L v 0 = atomEqual (L.left v) (L.right v) := by
  funext y
  apply propext
  cases hl : y (L.left v) <;> cases hr : y (L.right v) <;>
    norm_num [atomLetter,letterCode,atomEqual,splitLetter,liftBits,hl,hr]

def signIndex (b : Bool) : Fin 3 := if b then 2 else 1

theorem atom_sign_letter (b : Bool) :
    atomLetter L v (signIndex b) = atomSign (L.left v) (L.right v) b := by
  funext y
  apply propext
  cases b <;> cases hl : y (L.left v) <;> cases hr : y (L.right v) <;>
    norm_num [atomLetter,letterCode,atomSign,splitLetter,liftBits,signIndex,hl,hr]

theorem atomHistory_step (hv : v ∈ U) (he : (τ v).val = d)
    (hy : y ∈ atomHistory L n U τ (d+1) x) :
    atomHistory L n U τ d y =
    {z ∈ atomHistory L n U τ (d+1) x | atomLetter L v (letterCode L v y) z} := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1,fun i hi h => (hy.2 i hi h).trans (hz.2 i hi (by omega))⟩,
      letterCode_iff.mpr (hz.2 v hv he.ge).symm⟩
  rintro ⟨hz,h⟩
  refine ⟨hz.1,?_⟩
  intro i hi hd
  by_cases h' : i = v
  · subst i; exact (letterCode_iff.mp h).symm
  have hne : (τ i).val ≠ (τ v).val := fun e => h' (τ.injective (Fin.ext e))
  have ht : d+1 ≤ (τ i).val := by omega
  exact (hy.2 i hi ht).symm.trans (hz.2 i hi ht)

theorem atomHistory_idle (hv : ¬∃ v ∈ U, (τ v).val = d) :
    atomHistory L n U τ (d+1) x = atomHistory L n U τ d x := by
  ext y
  exact ⟨fun h => ⟨h.1,fun i hi he => h.2 i hi
    (lt_of_le_of_ne he (fun h => hv ⟨i,hi,h.symm⟩))⟩,
    fun h => ⟨h.1,fun i hi he => h.2 i hi (by omega)⟩⟩

theorem atomHistory_full (hk : k-1 ≤ d) :
    atomHistory L n U τ d x = {z | liftBits z ∈ rowSpace L n} := by
  ext y
  exact ⟨fun h => h.1,fun h => ⟨h,fun i _ hi => (not_le_of_gt (τ i).isLt (hk.trans hi)).elim⟩⟩

def atomMass (q : BitColumn k → ℝ) (X : Set (BitColumn k)) := eventMass q (fun y => y ∈ X)

def atomTest (W : RowSpace k) (X : Set (BitColumn k)) := {y ∈ X | liftBits y ∈ W}

def atomPart (X : Set (BitColumn k)) (L : SplitRows k) (v : Slot k) (a : Fin 3) :=
  {z ∈ X | atomLetter L v a z}

def atomNonzero (X : Set (BitColumn k)) (L : SplitRows k) (v : Slot k) :=
  {z ∈ X | ¬atomLetter L v 0 z}

def atomRatio (q : BitColumn k → ℝ) (W : RowSpace k) (X : Set (BitColumn k)) :=
  3 * atomMass q (atomTest W X) ≤ 2 * atomMass q X

theorem atomMass_nonneg {q : BitColumn k → ℝ} (hq : ∀ x, 0 ≤ q x) (X : Set (BitColumn k)) :
    0 ≤ atomMass q X := sum_nonneg fun x _ => by split <;> simp [hq x]

theorem atomMass_sub {q : BitColumn k → ℝ} (hq : ∀ x, 0 ≤ q x)
    (W : RowSpace k) (X : Set (BitColumn k)) :
    atomMass q (atomTest W X) ≤ atomMass q X := by
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ∈ X <;> simp [atomTest,h]
  split <;> simp [hq x]

theorem atomMass_zero {q : BitColumn k → ℝ} {X : Set (BitColumn k)} {W : RowSpace k}
    {E : BitColumn k → Prop} (h : ¬atomHit X W E) :
    atomMass q (atomTest W {y ∈ X | E y}) = 0 := by
  apply sum_eq_zero
  intro y _
  exact ite_eq_right fun hy => h ⟨y,hy.1.1,hy.1.2,hy.2⟩

theorem atomMass_add (q : BitColumn k → ℝ) (X : Set (BitColumn k)) (L : SplitRows k) (v : Slot k) :
    atomMass q X = atomMass q (atomPart X L v 0) + atomMass q (atomNonzero X L v) := by
  unfold atomMass eventMass
  rw [←sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    by_cases h : atomLetter L v 0 x <;> simp [atomPart,atomNonzero,h]

theorem atomMass_split (q : BitColumn k → ℝ) (X : Set (BitColumn k)) (L : SplitRows k)
    (v : Slot k) (b : Bool) : atomMass q (atomNonzero X L v) =
    atomMass q (atomPart X L v (signIndex b)) + atomMass q (atomPart X L v (signIndex (!b))) := by
  unfold atomMass eventMass
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases b <;> generalize h : letterCode L v x = a <;> fin_cases a <;>
    norm_num [atomNonzero,atomPart,atomLetter,signIndex,h]

theorem atom_test_part (X : Set (BitColumn k)) (W : RowSpace k) (L : SplitRows k) (v : Slot k)
    (a : Fin 3) :
    atomPart (atomTest W X) L v a = atomTest W (atomPart X L v a) := by
  ext; simp [atomPart,atomTest,and_assoc,and_comm]

end
end Rigidity
