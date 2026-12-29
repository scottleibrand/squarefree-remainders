import Rigidity.LowerOrderMax
import Rigidity.ConvAttainment

/-! One finite conditional Gibbs update. The output leaves every old observation
unchanged and pays the Bellman value in expectation. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {E S : X → X → Prop} {u V a : X → ℝ}

structure LowerOrderKernel (E S : X → X → Prop) (u V : X → ℝ) where
  c : X → Fin 3
  w : X → Fin 3 → ℝ
  F : X × Fin 3 → X
  base : Equivalence E
  fine : Equivalence S
  joint : ∀ x y, S x y ↔ E x y ∧ c x = c y
  pos : ∀ x i, 0 ≤ w x i
  total : ∀ x, ∑ i, w x i = 1
  strict : ∀ x, 0 < w x (c x)
  fixed : ∀ x y, E x y → w x = w y
  pay : ∀ x, log (w x (c x)) = u x - V x
  value : ∀ x y, E x y → V x = V y
  keep : ∀ b, E b.1 (F b)
  code : ∀ b, 0 < w b.1 b.2 → c (F b) = b.2

namespace LowerOrderKernel
variable (K : LowerOrderKernel E S u V)

def law (a : X → ℝ) (b : X × Fin 3) := a b.1 * K.w b.1 b.2
def update (a : X → ℝ) := finitePush K.F (K.law a)

theorem lawProb (ha : a ∈ probVectors X) : K.law a ∈ probVectors _ := by
  refine ⟨fun b => mul_nonneg (ha.1 _) (K.pos _ _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [law,←mul_sum,K.total,mul_one,ha.2]

theorem legal (ha : a ∈ probVectors X) : K.update a ∈ probVectors _ :=
  pushed_prob _ (K.lawProb ha)

theorem match_sum (a f : X → ℝ) (hf : ∀ x y, E x y → f x = f y) :
    ∑ x, K.update a x * f x = ∑ x, a x * f x := by
  have h : ∑ y, finitePush K.F (K.law a) y * f y =
      ∑ x, K.law a x * f (K.F x) := by
    rw [← sum_fiberwise univ K.F (fun x => K.law a x * f (K.F x))]
    exact sum_congr rfl fun y _ => by
      rw [finitePush,sum_mul]
      refine sum_congr rfl fun b hb => ?_
      rw [(mem_filter.mp hb).2]
  unfold update
  rw [h,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by
    simp only [law,←(fun b => hf _ _ (K.keep b)),←sum_mul,←mul_sum,K.total,mul_one]

theorem mixed (a : X → ℝ) (x : X) :
    pressMixed (K.law a) (fun y b => S y (K.F b)) x = blockMass a E x * K.w x (K.c x) := by
  rw [pressMixed,Fintype.sum_prod_type,blockMass,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have h (i : Fin 3) : E x (K.F (y,i)) ↔ E x y :=
    ⟨fun e => K.base.trans e (K.base.symm (K.keep (y,i))),
      fun e => K.base.trans e (K.keep (y,i))⟩
  have he (i : Fin 3) : (if S x (K.F (y,i)) then K.law a (y,i) else 0) =
      if E x y ∧ K.c x = i then a y * K.w y i else 0 := by
    rcases (K.pos y i).eq_or_lt with e|e
    · simp [law,←e]
    simp only [K.joint,h,K.code (y,i) e,law]
  simp_rw [he]
  by_cases hh : E x y
  · simp [hh,←K.fixed x y hh]
  simp [hh]

end LowerOrderKernel

end
end Rigidity
