import Rigidity.GradeEntropy

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Module
variable {r : ℕ}

/-- Conditional credits are allowed to come from different orders in
different intervals. The payment test is for initial segments of time. -/
structure GradeData (k r : ℕ) where
  L : SplitRows k
  A : Fin (r+1) → SplitSet k
  p : Prices k
  price : ∀ i j, splitAncestor L i j → p i < p j
  grows : Monotone A
  w : Fin (r+1) → ℝ
  hw : ∀ i, 0 ≤ w i
  b : ℝ
  q : Fin (r+1) → BitColumn k → ℝ
  g : Fin (r+1) → Prices k
  hq : ∀ i, gradeLaw L p (A i) (g i) (q i)
  pays : ∀ v, ∀ D : Fin (r+1) → Prop, (∀ i j, i ≤ j → D j → D i) →
    (∃ i, v ∈ A i ∧ D i) →
    (if v ∈ A (Fin.last r) ∧ D (Fin.last r) then b else 0) <
      ∑ i, if v ∈ A i ∧ D i then w i * (g i v - 1) else 0

variable (G : GradeData k r)

def stageBudget (i : Fin (r+1)) (U : SplitSpace k) :=
  quotH (G.q i) (letters G.L) U + (finrank ℚ U : ℝ)

def pathBudget (W : Fin (r+1) → SplitSpace k) :=
  ∑ i, G.w i * stageBudget G i (W i) + G.b * (finrank ℚ (W (Fin.last r)) : ℝ)

def axesPath (B : Fin (r+1) → SplitSet k) := fun i => axesOf (B i)

def untilPrice (a : ℝ) := fun i => uptoAxes (G.A i) G.p a
def beforePrice (a : ℝ) := fun i => lowAxes (G.A i) G.p a

theorem dimension_modular (U V : SplitSpace k) :
    (finrank ℚ (U ⊔ V : SplitSpace k) : ℝ) + finrank ℚ (U ⊓ V : SplitSpace k) = (finrank ℚ U : ℝ) + finrank ℚ V := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V

theorem stage_submodular (i : Fin (r+1)) (U V : SplitSpace k) :
    stageBudget G i (U ⊔ V) + stageBudget G i (U ⊓ V) ≤ stageBudget G i U + stageBudget G i V := by
  let X := letters G.L
  have h := conditioning_nonnegative_law (G.q i) (G.hq i).1.1 (sameCoset X U)
    (sameCoset X (U ⊔ V)) (sameCoset X V) (cosetEquiv ..) (cosetEquiv ..) (cosetEquiv ..)
      (fun _ _ h => Submodule.mem_sup_right h)
  have e : joint (sameCoset X U) (sameCoset X (U ⊔ V)) = sameCoset X U := by
    ext a b
    exact ⟨fun h => h.1,fun h => ⟨h,Submodule.mem_sup_left h⟩⟩
  rw [e] at h
  change quotH (G.q i) X (U ⊓ V) - quotH (G.q i) X V ≤
    quotH (G.q i) X U - quotH (G.q i) X (U ⊔ V) at h
  unfold stageBudget
  unfold X at h
  linarith [dimension_modular U V]

theorem path_submodular (W Z : Fin (r+1) → SplitSpace k) :
    pathBudget G (W ⊔ Z) + pathBudget G (W ⊓ Z) ≤ pathBudget G W + pathBudget G Z := by
  simp only [pathBudget,Pi.sup_apply,Pi.inf_apply]
  rw [add_add_add_comm,add_add_add_comm (∑ i, G.w i * stageBudget G i (W i)),
    ← sum_add_distrib,← sum_add_distrib,← mul_add,← mul_add,dimension_modular]
  refine add_le_add_left (sum_le_sum fun i _ => ?_) _
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (stage_submodular G i _ _) (G.hw i)

theorem dim_gap (A B : SplitSet k) (h : B ⊆ A) :
    (finrank ℚ (axesOf A) : ℝ) - finrank ℚ (axesOf B) =
    ∑ v : Slot k, if v ∈ A ∧ v ∉ B then (1:ℝ) else 0 := by
  rw [axesOf_rank,axesOf_rank,← sum_filter]
  have he : (univ.filter (fun v => v ∈ A ∧ v ∉ B)) = A \ B := by ext; simp
  simp [he,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

theorem stage_gain (a : ℝ) (i : Fin (r+1)) {B : SplitSet k}
    (hl : beforePrice G a i ⊆ B) (hu : B ⊆ untilPrice G a i) :
    (∑ v : Slot k, if v ∈ untilPrice G a i ∧ v ∉ B then G.g i v - 1 else 0) ≤
      stageBudget G i (axesOf B) - stageBudget G i (axesOf (untilPrice G a i)) := by
  have he : (univ.filter fun v => v ∈ untilPrice G a i ∧ v ∉ B) = untilPrice G a i \ B := by
    ext; simp
  have hd := dim_gap _ _ hu
  rw [← sum_filter,he] at hd
  have h := axis_entropy_gain (G.hq i) a hl hu
  rw [← sum_filter,he,sum_sub_distrib]
  unfold stageBudget untilPrice at *
  linarith

def priceLoss (a : ℝ) (B : Fin (r+1) → SplitSet k) (v : Slot k) :=
  (∑ i, if v ∈ untilPrice G a i ∧ v ∉ B i then G.w i * (G.g i v - 1) else 0) -
    if v ∈ untilPrice G a (Fin.last r) ∧ v ∉ B (Fin.last r) then G.b else 0

theorem loss_pos (a : ℝ) (B : Fin (r+1) → SplitSet k) (hm : Monotone B) (v : Slot k)
    (hv : ∃ i, v ∈ untilPrice G a i ∧ v ∉ B i) : 0 < priceLoss G a B v := by
  obtain ⟨i,hi,he⟩ := hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hi
  have h := G.pays v (fun j => v ∉ B j) (fun j t h hj ht => hj (hm h ht)) ⟨i,hv,he⟩
  simp [priceLoss,untilPrice,uptoAxes,hp,sub_pos]
  convert h using 1 <;> congr!

theorem coordinate_minimum (a : ℝ) (B : Fin (r+1) → SplitSet k) (hm : Monotone B)
    (hl : ∀ i, beforePrice G a i ⊆ B i) (hu : ∀ i, B i ⊆ untilPrice G a i)
    (hne : B ≠ untilPrice G a) :
    pathBudget G (axesPath (untilPrice G a)) < pathBudget G (axesPath B) := by
  have hpos : 0 < ∑ v, priceLoss G a B v := by
    refine sum_pos' (fun v _ => ?_) ?_
    · by_cases h : ∃ i, v ∈ untilPrice G a i ∧ v ∉ B i
      · exact (loss_pos G a B hm v h).le
      simp [priceLoss,show ∀ i, ¬(v ∈ untilPrice G a i ∧ v ∉ B i) by simpa only [not_exists] using h]
    by_contra! e
    apply hne
    funext i
    refine Subset.antisymm (hu i) (fun v hv => ?_)
    by_contra hn
    exact (loss_pos G a B hm v ⟨i,hv,hn⟩).not_ge (e v (mem_univ _))
  have hw := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (stage_gain G a i (hl i) (hu i)) (G.hw i)
  simp only [mul_sub, sum_sub_distrib] at hw
  simp only [priceLoss,sum_sub_distrib] at hpos
  rw [sum_comm] at hpos
  have hd := congrArg (G.b * ·) (dim_gap _ _ (hu (Fin.last r)))
  simp only [mul_sub,mul_sum,mul_ite,mul_one,mul_zero] at hw hd
  simp only [mul_sub,mul_one] at hpos
  unfold pathBudget axesPath
  linarith

end
end Rigidity
