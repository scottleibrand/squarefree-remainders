import Rigidity.SpectralSpace

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}

def spectralAt (T : Bool → C(X,X)) : X → List Bool → X
  | x, [] => x
  | x, i :: w => spectralAt T (T i x) w

def spectralPrice (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) : X → List Bool → ℝ
  | _, [] => 1
  | x, i :: w => r i x * spectralPrice T r (T i x) w

theorem spectralAt_append (T : Bool → C(X,X)) (x : X) (u v : List Bool) :
    spectralAt T x (u ++ v) = spectralAt T (spectralAt T x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih _

theorem spectralPrice_append (T : Bool → C(X,X)) (r : Bool → C(X,ℝ))
    (x : X) (u v : List Bool) :
    spectralPrice T r x (u ++ v) = spectralPrice T r x u *
      spectralPrice T r (spectralAt T x u) v := by
  induction u generalizing x with
  | nil => simp [spectralAt,spectralPrice]
  | cons i u ih =>
    simp only [List.cons_append,spectralPrice,spectralAt,ih,mul_assoc]

theorem spectralPrice_lower (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (x : X)
    (w : List Bool) : 1 ≤ spectralPrice T r x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [spectralPrice]
    exact one_le_mul_of_one_le_of_one_le (by linarith [hr i x]) (ih _)

theorem spectralPrice_pos (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (x : X)
    (w : List Bool) : 0 < spectralPrice T r x w :=
  zero_lt_one.trans_le (spectralPrice_lower T hr x w)

theorem spectralPrice_step (T : Bool → C(X,X)) (r : Bool → C(X,ℝ))
    (x : X) (u : List Bool) (i : Bool) :
    spectralPrice T r x (u ++ [i]) = spectralPrice T r x u * r i (spectralAt T x u) := by
  rw [spectralPrice_append,spectralPrice,spectralPrice,mul_one]

theorem spectralAt_step (T : Bool → C(X,X)) (x : X) (u : List Bool) (i : Bool) :
    spectralAt T x (u ++ [i]) = T i (spectralAt T x u) := by
  rw [spectralAt_append,spectralAt,spectralAt]

end
end Rigidity
