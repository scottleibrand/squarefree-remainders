import Rigidity.HullCompact
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dual transfer argument. The first game has two compact
convex strategy sets. The second game produces nonnegative flows
on the internal edges, without differentiation of the support function. -/

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def priceEval (p g : ι → ℝ) := ∑ i, p i * g i

omit [Fintype ι] [Fintype κ] in
private theorem saddle_aux (X : Set (ι → ℝ)) (Y : Set (κ → ℝ))
    (f : (ι → ℝ) → (κ → ℝ) → ℝ)
    (xne : X.Nonempty) (yne : Y.Nonempty)
    (xc : Convex ℝ X) (yc : Convex ℝ Y) (xk : IsCompact X) (yk : IsCompact Y)
    (xf : ∀ y, Continuous (fun x => f x y)) (yf : ∀ x, Continuous (f x))
    (xl : ∀ x y z a b, f (a • x + b • y) z = (a : ℝ)*f x z + (b : ℝ)*f y z)
    (yl : ∀ x y z a b, f x (a • y + b • z) = (a : ℝ)*f x y + (b : ℝ)*f x z) :
    ∃ p ∈ X, ∃ g ∈ Y, IsSaddlePointOn X Y f p g := by
  refine Sion.exists_isSaddlePointOn' xne xk (fun y _ => (xf y).lowerSemicontinuous.lowerSemicontinuousOn X)
    (fun z _ => ConvexOn.quasiconvexOn ⟨xc,?_⟩) yc yk
    (fun x _ => (yf x).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun x _ => ConcaveOn.quasiconcaveOn ⟨yc,?_⟩) xc yne
  · exact fun x _ y _ a b _ _ _ => (xl x y z a b).le
  · exact fun y _ z _ a b _ _ _ => (yl x y z a b).ge

theorem saddle_eval {X Y : Set (ι → ℝ)} (xne : X.Nonempty) (yne : Y.Nonempty)
    (xc : Convex ℝ X) (yc : Convex ℝ Y) (xk : IsCompact X) (yk : IsCompact Y) :
    ∃ p ∈ X, ∃ g ∈ Y, IsSaddlePointOn X Y priceEval p g := by
  refine saddle_aux _ _ _ xne yne xc yc xk yk ?_ ?_ ?_ ?_
  · intro y; unfold priceEval; fun_prop
  · intro x; unfold priceEval; fun_prop
  · intro x y z a b
    simp only [priceEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, mul_sum]
  · intro x y z a b
    simp only [priceEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      ← mul_sum, mul_left_comm (x _) a, mul_left_comm (x _) b]


def flowValid (edge : ι → ι → Prop) (f : ι → ι → ℝ) :=
  (∀ i j, 0 ≤ f i j) ∧ ∀ i j, ¬ edge i j → f i j = 0

def flowGain (c : ℝ) (f : ι → ι → ℝ) (i : ι) :=
  c * ∑ j, f i j - ∑ j, f j i

private def flowPart (edge : ι → ι → Prop) (y : Option (ι × ι) → ℝ) (i j : ι) :=
  if edge i j then y (some (i,j)) else 0

private def flowPay (edge : ι → ι → Prop) (c : ℝ) (g x : ι → ℝ)
    (y : Option (ι × ι) → ℝ) :=
  y none * priceEval x g + ∑ i, ∑ j, flowPart edge y i j * (c*x i - x j)

theorem convex_probVec (ι : Type) [Fintype ι] : Convex ℝ (probVectors ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2,hy.2,mul_one,hab]

theorem single_mem_probVec [DecidableEq ι] (i : ι) : Pi.single i (1:ℝ) ∈ probVectors ι := by
  refine ⟨fun j => ?_,?_⟩
  · rw [Pi.single_apply]; split <;> norm_num
  · simp [Pi.single_apply]

private theorem flow_saddle (edge : ι → ι → Prop) (c : ℝ) (g : ι → ℝ)
    (ne : (probVectors ι).Nonempty) :
    ∃ x ∈ probVectors ι, ∃ y ∈ probVectors (Option (ι × ι)),
      IsSaddlePointOn (probVectors ι) (probVectors (Option (ι × ι))) (flowPay edge c g) x y := by
  refine saddle_aux _ _ _ ne ⟨_,single_mem_probVec none⟩
    (convex_probVec ..) (convex_probVec ..) (probVectors_compact ..)
    (probVectors_compact ..) ?_ ?_ ?_ ?_
  · intro y; unfold flowPay priceEval; fun_prop
  · intro x
    have h (i j) : Continuous (fun y => flowPart edge y i j) := by
      unfold flowPart; by_cases e : edge i j <;> simp only [e, ite_true, ite_false] <;> fun_prop
    unfold flowPay
    refine Continuous.add (by fun_prop) ?_
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Continuous.mul (h i j) continuous_const
  · intro x y z a b
    have e : priceEval (a • x + b • y) g = a*priceEval x g + b*priceEval y g := by
      simp only [priceEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, mul_sum]
    unfold flowPay
    rw [e,mul_add a,mul_add b,add_add_add_comm (a * _) (a * _) (b * _) (b * _)]
    congr 1
    · ring
    · simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · intro x y z a b
    unfold flowPay
    rw [mul_add a,mul_add b,add_add_add_comm (a * _) (a * _) (b * _) (b * _)]
    congr 1
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    · simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold flowPart
      split
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
      · ring


private theorem flowPay_single [DecidableEq ι] (edge : ι → ι → Prop) (c : ℝ) (g : ι → ℝ)
    (y : Option (ι × ι) → ℝ) (i : ι) :
    flowPay edge c g (Pi.single i 1) y =
      y none * g i + flowGain c (flowPart edge y) i := by
  let f := flowPart edge y
  have h (x : ι → ℝ) :
      (∑ j, ∑ k, f j k * (c*x j - x k)) = ∑ j, x j * flowGain c f j := by
    simp only [flowGain,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm (f := fun j k => f j k * x k)]
    congr 1
    · exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  unfold flowPay priceEval
  rw [h]
  simp [Pi.single_apply,ite_mul,f]

private theorem flowPay_none (edge : ι → ι → Prop) (c : ℝ) (g x : ι → ℝ) :
    flowPay edge c g x (Pi.single none 1) = priceEval x g := by
  simp [flowPay,flowPart]

private theorem flowPay_some (edge : ι → ι → Prop) (c : ℝ) (g x : ι → ℝ)
    (i j : ι) (he : edge i j) :
    flowPay edge c g x (Pi.single (some (i,j)) 1) = c*x i - x j := by
  have part (u v : ι) : flowPart edge (Pi.single (some (i,j)) 1) u v =
      if u = i then if v = j then 1 else 0 else 0 := by
    by_cases eu : u = i
    · subst u
      by_cases ev : v = j
      · subst v; simp [flowPart,he]
      · simp [flowPart,ev]
    · simp [flowPart,eu]
  simp only [flowPay,part,ite_mul,one_mul,zero_mul]
  simp

def flowPrices (edge : ι → ι → Prop) (c : ℝ) :=
  {p ∈ probVectors ι | ∀ i j, edge i j → c*p i ≤ p j}


theorem positive_flow {edge : ι → ι → Prop} {c : ℝ} {g : ι → ℝ}
    (hne : (flowPrices edge c).Nonempty)
    (h : ∀ q ∈ flowPrices edge c, 0 < priceEval q g) :
    ∃ f : ι → ι → ℝ, flowValid edge f ∧ ∀ i, 0 < g i + flowGain c f i := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨x,hx,y,hy,hs⟩ := flow_saddle edge c g ⟨z,hz.1⟩
  have hpos (p : ι → ℝ) (hp : p ∈ probVectors ι) : 0 < flowPay edge c g p y := by
    by_cases hq : ∀ i j, edge i j → c*x i ≤ x j
    · have h0 := hs p hp _ (single_mem_probVec none)
      rw [flowPay_none] at h0
      exact (h x ⟨hx,hq⟩).trans_le h0
    push Not at hq
    obtain ⟨i,j,he,hij⟩ := hq
    have h0 := hs p hp _ (single_mem_probVec (some (i,j)))
    rw [flowPay_some _ _ _ _ _ _ he] at h0
    exact (sub_pos.mpr hij).trans_le h0
  have yn : 0 < y none := by
    by_contra! hl
    have hn : y none = 0 := le_antisymm hl (hy.1 _)
    apply (hpos z hz.1).not_ge
    rw [flowPay,hn,zero_mul,zero_add]
    refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
    unfold flowPart
    split
    · exact mul_nonpos_of_nonneg_of_nonpos (hy.1 _) (sub_nonpos.mpr (hz.2 i j ‹_›))
    · exact (zero_mul _).le
  let f : ι → ι → ℝ := fun i j => flowPart edge y i j / y none
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j
    apply div_nonneg _ yn.le
    unfold flowPart
    split
    · exact hy.1 _
    · exact le_rfl
  · intro i j he; simp [f,flowPart,he]
  · intro i
    have hp := hpos _ (single_mem_probVec i)
    rw [flowPay_single] at hp
    have he : flowGain c f i = flowGain c (flowPart edge y) i / y none := by
      simp only [f,flowGain,div_eq_mul_inv,← sum_mul,sub_mul,mul_assoc]
    rw [he,← mul_lt_mul_iff_of_pos_left yn, mul_add,mul_div_cancel₀ _ yn.ne',mul_zero]
    exact hp

end
end Rigidity
