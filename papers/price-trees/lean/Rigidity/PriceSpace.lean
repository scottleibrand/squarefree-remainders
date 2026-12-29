import Rigidity.SpectralLabels
import Rigidity.LowerOrderPressure
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-! The compact space of admissible infinite price trees. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}

abbrev PriceBox := List Bool → Bool → Set.Icc (5/2:ℝ) 5

def priceShift (u : List Bool) (x : PriceBox) : PriceBox :=
  fun w => x (u ++ w)

theorem priceShift_append (u v : List Bool) (x : PriceBox) :
    priceShift v (priceShift u x) = priceShift (u ++ v) x := by
  ext
  simp [priceShift]

def priceAt (x : PriceBox) : List Bool → ℝ
  | [] => 1
  | b::w => (x [] b : ℝ) * priceAt (priceShift [b] x) w

theorem priceAt_pos (x : PriceBox) (w : List Bool) : 0 < priceAt x w := by
  induction w generalizing x with
  | nil => simp [priceAt]
  | cons b w ih => exact mul_pos (lt_of_lt_of_le (by norm_num) (x [] b).2.1) (ih _)

theorem priceAt_append (u v : List Bool) (x : PriceBox) :
    priceAt x (u ++ v) = priceAt x u * priceAt (priceShift u x) v := by
  induction u generalizing x with
  | nil => simp only [List.nil_append,priceAt,one_mul]; rfl
  | cons b w ih =>
    simp only [List.cons_append,priceAt,ih,priceShift_append,List.nil_append,mul_assoc]

theorem priceAt_child (u : List Bool) (b : Bool) (x : PriceBox) :
    priceAt x (u ++ [b]) = priceAt x u * (x u b : ℝ) := by
  simp [priceAt_append,priceAt,priceShift]

theorem priceShift_cont (w : List Bool) : Continuous (priceShift w) :=
  continuous_pi fun _ => continuous_apply _

theorem priceAt_cont (w : List Bool) : Continuous (fun x => priceAt x w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    exact (continuous_subtype_val.comp ((continuous_apply b).comp (continuous_apply []))).mul
      (ih.comp (priceShift_cont [b]))

def priceAdmissible (x : PriceBox) : Prop :=
  ∀ (u : List Bool) {m : ℕ}, 2 ≤ m → ∀ {M : SplitRows m} {V : Slot m → List Bool},
    SpectralLabels M V → ∀ A, lowerIdeal M A → A.Nonempty →
      log 3 - 1 ≤ lowerSurplus M A (fun i => priceAt (priceShift u x) (V i))

theorem priceAdmissible_closed : IsClosed {x | priceAdmissible x} := by
  simp only [priceAdmissible,Set.ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun m => isClosed_iInter fun _ =>
    isClosed_iInter fun M => isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have h : Continuous (fun x i => priceAt (priceShift u x) (V i)) :=
    continuous_pi fun i => (priceAt_cont _).comp (priceShift_cont u)
  exact isClosed_le continuous_const (((lowerPress_continuous M A).comp h).sub
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp h))

abbrev PriceSpace := {x : PriceBox // priceAdmissible x}

instance : CompactSpace PriceSpace := isCompact_iff_compactSpace.mp priceAdmissible_closed.isCompact

def priceChild (b : Bool) : C(PriceSpace,PriceSpace) :=
  ⟨fun x => ⟨priceShift [b] x.val,by
    intro u m hm M V h A hA hn
    rw [priceShift_append]
    exact x.property _ hm h A hA hn⟩,
   ((priceShift_cont [b]).comp continuous_subtype_val).subtype_mk _⟩

def priceRatio (b : Bool) : C(PriceSpace,ℝ) :=
  ⟨fun x => x.val [] b, continuous_subtype_val.comp ((continuous_apply b).comp
    ((continuous_apply []).comp continuous_subtype_val))⟩

theorem priceRatio_bounds (b : Bool) (x : PriceSpace) :
    5/2 ≤ priceRatio b x ∧ priceRatio b x ≤ 5 := (x.val [] b).property


end
end Rigidity
