import CappedChord
import DrawStop
namespace CapHistory
open MeasureTheory Real StefGeom TripleCap Set
open scoped ENNReal
noncomputable section
abbrev Hist := ℕ → ℝ
abbrev State := ℕ × Hist × ℝ × ℝ

structure Model where
  seed : Set ℝ
  compact : IsCompact seed
  positive : 0 < length seed
  K : ℕ
  horizon : ℕ

def push (y : ℝ) (h : Hist) : Hist
  | 0 => y
  | j+1 => h j

def advance (Z : ℕ → Set ℝ) (y : ℝ) (k : ℕ) := capped (Z k) (side Z k) y
lemma nextCompact {Z : ℕ → Set ℝ} (h : ∀ k, IsCompact (Z k)) (y : ℝ) (k : ℕ) :
    IsCompact (advance Z y k) := by
  have sc : IsCompact (side Z k) := by cases k with
    | zero => exact isCompact_empty
    | succ j => exact h j
  exact ((h k).union ((Homeomorph.addLeft (-y)).isCompact_preimage.mpr sc)).union
      ((Homeomorph.addLeft y).isCompact_preimage.mpr sc)

lemma nextMono {Z : ℕ → Set ℝ} (h : Monotone Z) (y : ℝ) :
    Monotone (advance Z y) := by
  have sm : Monotone (side Z) := by
    intro i j hij
    cases i with
    | zero => exact empty_subset _
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact h (show i ≤ j by omega)
  intro i j hij
  exact union_subset_union (union_subset_union (h hij) (preimage_mono (sm hij)))
    (preimage_mono (sm hij))

lemma completePos (W : ℕ → ℝ) (hw : ∀ i, 0 < W i) (n k : ℕ) : 0 < complete W n k := by
  induction n generalizing W with
  | zero => exact hw k
  | succ n ih =>
    apply ih (TripleCap.next W)
    intro i
    cases i with
    | zero => exact hw 0
    | succ j => exact add_pos (hw _) (mul_pos (by norm_num) (hw _))

lemma completeMeas {α : Type*} [MeasurableSpace α] (W : α → ℕ → ℝ)
    (hw : ∀ i, Measurable (fun x => W x i)) (n k : ℕ) :
    Measurable (fun x => complete (W x) n k) := by
  induction n generalizing W with
  | zero => exact hw k
  | succ n ih =>
    apply ih (fun x => TripleCap.next (W x))
    intro i
    cases i with
    | zero => exact hw 0
    | succ j => exact (hw _).add (measurable_const.mul (hw _))

namespace Model
variable (M : Model)
def build : ℕ → Hist → ℕ → Set ℝ
  | 0,_,_ => M.seed
  | n+1,h,k => advance (build n (fun i => h (i+1))) (h 0) k

def Z (x : State) := M.build x.1 x.2.1

lemma properties (x : State) :
    Monotone (M.Z x) ∧ ∀ k, IsCompact (M.Z x k) ∧ M.seed ⊆ M.Z x k := by
  suffices ∀ n h, Monotone (M.build n h) ∧ ∀ k, IsCompact (M.build n h k) ∧
      M.seed ⊆ M.build n h k from this _ _
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ _ _ => Subset.rfl,fun _ => ⟨M.compact,Subset.rfl⟩⟩
  | succ n ih =>
    intro h
    obtain ⟨m,c⟩ := ih (fun i => h (i+1))
    exact ⟨nextMono m _,fun k => ⟨nextCompact (fun j => (c j).1) _ k,
      fun _ hz => Or.inl (Or.inl ((c k).2 hz))⟩⟩

lemma positiveG (x : State) (n : ℕ) : 0 < complete (widths (M.Z x)) n M.K := by
  apply completePos
  intro k
  obtain ⟨c,h⟩ := (M.properties x).2 k
  exact M.positive.trans_le (measureReal_mono h c.measure_lt_top.ne)

lemma graphAux {α : Type*} [MeasurableSpace α] (n : ℕ) (h : α → Hist)
    (mh : Measurable h) (y : α → ℝ) (my : Measurable y) (k : ℕ) :
    MeasurableSet {a | y a ∈ M.build n (h a) k} := by
  induction n generalizing k h y with
  | zero => exact M.compact.measurableSet.preimage my
  | succ n ih =>
    let g := fun a (i : ℕ) => h a (i+1)
    have mg : Measurable g := Measurable.of_eval fun i => (measurable_pi_apply (i+1)).comp mh
    have ss (f : α → ℝ) (mf : Measurable f) :
        MeasurableSet {a | f a ∈ side (M.build n (g a)) k} := by
      cases k with
      | zero => exact MeasurableSet.empty
      | succ j => exact ih g mg f mf j
    have mz := (measurable_pi_apply 0).comp mh
    exact ((ih g mg y my k).union (ss _ (mz.neg.add my))).union (ss _ (mz.add my))

lemma graph (k : ℕ) : MeasurableSet {p : State × ℝ | p.2 ∈ M.Z p.1 k} := by
  rw [measurableSet_setOfPred]
  let f := fun p : ℕ × ((Hist × ℝ × ℝ) × ℝ) => p.2.2 ∈ M.build p.1 p.2.1.1 k
  have mf : Measurable f := measurable_from_prod_countable_right (fun n =>
    measurableSet_setOfPred.mp (M.graphAux n _ measurable_fst.fst _ measurable_snd k))
  exact mf.comp (show Measurable (fun p : State × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)

lemma widthM (k : ℕ) : Measurable (fun x => widths (M.Z x) k) := by
  have m : Measurable (Function.uncurry (fun x y => Cluster.flag (M.Z x k) y)) :=
    measurable_const.indicator (M.graph k)
  have r := m.lintegral_prod_right (ν:=volume)
  have h (x) := ((M.properties x).2 k).1.measurableSet
  simp_rw [Cluster.area _ (h _)] at r
  exact r.ennreal_toReal

lemma momentM (k : ℕ) : Measurable (fun x => moment (M.Z x k)) := by
  have m : Measurable (Function.uncurry
      (fun x => (M.Z x k).indicator (fun y : ℝ => y^2))) :=
    (measurable_snd.pow_const 2).indicator (M.graph k)
  have r := (m.stronglyMeasurable.integral_prod_right (ν:=volume)).measurable
  have h (x) := ((M.properties x).2 k).1.measurableSet
  simp_rw [integral_indicator (h _)] at r
  exact r
end Model
end
end CapHistory
