import Rigidity.SharpFlowRoot
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


def sharpShare (L : SplitRows k) (v w : Slot k) : ℝ := if sharpSole L v w then 1 else 1/2

def sharpInput (L : SplitRows k) (p : Prices k) (w : Slot k) :=
  ∑ v, if directSplit L v w then sharpShare L v w * (sharpJ * p v) else 0

def sharpBonus (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (v w : Slot k) : Prop :=
  v.val = 0 ∧ (sharpSole L v w ∨ w ∉ bottomSet L ∨
    ∃ i ∈ bottomSet L, directSplit L v i ∧ τ i < τ w)

def sharpPay (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k)
    (v w : Slot k) : ℝ :=
  if directSplit L v w then
    sharpShare L v w * (p v + sharpInput L p v) +
      (if sharpBonus L τ v w then 1 else 0)
  else 0

def sharpIn (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k)
    (w : Slot k) := ∑ v, sharpPay L τ p v w

theorem sharpIn_direct (hd : directSplit L v w) :
    sharpIn L τ p w = sharpShare L v w * (p v + sharpInput L p v) +
      (if sharpBonus L τ v w then 1 else 0) := by
  rw [sharpIn,sum_eq_single v]
  · simp only [sharpPay,hd,↓reduceIte]
  · intro i _ hi
    simp [sharpPay,show ¬directSplit L i w from fun h => hi (h.unique hd)]
  simp

theorem sharpInput_direct (hd : directSplit L v w) :
    sharpInput L p w = sharpShare L v w * (sharpJ * p v) := by
  rw [sharpInput,sum_eq_single v]
  · simp [hd]
  · intro i _ hi
    simp [show ¬directSplit L i w from fun h => hi (h.unique hd)]
  simp

theorem sharpInput_root (hv : v.val = 0) : sharpInput L p v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  exact ite_eq_right (show ¬directSplit L i v from fun h =>
    (show i.val < v.val from h.1.1).not_ge (by omega))

theorem sharpIn_root (hv : v.val = 0) : sharpIn L τ p v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp [sharpPay,show ¬directSplit L i v from fun h =>
    (show i.val < v.val from h.1.1).not_ge (by omega)]

theorem sharpShare_bounds : 1/2 ≤ sharpShare L v w ∧ sharpShare L v w ≤ 1 := by
  unfold sharpShare
  split <;> norm_num

theorem sharpInput_pos (hp : ∀ i, 0 < p i) (v : Slot k) : 0 ≤ sharpInput L p v := by
  refine sum_nonneg fun i _ => ?_
  split
  · have hs := (sharpShare_bounds (L:=L) (v:=i) (w:=v)).1
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith [sharp_J_lb]) (hp i).le)
  exact le_rfl

theorem sharpPay_pos (hp : ∀ i, 0 < p i) (v w : Slot k) : 0 ≤ sharpPay L τ p v w := by
  unfold sharpPay
  split
  · exact add_nonneg (mul_nonneg (by linarith [(sharpShare_bounds (L:=L) (v:=v) (w:=w)).1])
      (add_nonneg (hp v).le (sharpInput_pos hp _))) (by split <;> norm_num)
  exact le_rfl

theorem sharpIn_cap (hp : ∀ i, 0 < p i)
    (hr : ∀ i j, directSplit L i j → ratio ≤ p j / p i) (v : Slot k) :
    p v + sharpInput L p v ≤ sharpJ * p v := by
  by_cases h : v.val = 0
  · rw [sharpInput_root h]
    nlinarith [hp v,sharp_J_lb]
  obtain ⟨u,hd⟩ := lowerOrder_parent (Nat.pos_of_ne_zero h) L
  rw [sharpInput_direct hd]
  have h₁ := (le_div_iff₀ (hp u)).mp (hr u v hd)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ sharpJ-1 by linarith [sharp_J_lb])
  have h₃ := mul_le_mul_of_nonneg_right (sharpShare_bounds (L:=L) (v:=u) (w:=v)).2
    (show 0 ≤ sharpJ*p u from mul_nonneg (by linarith [sharp_J_lb]) (hp _).le)
  linarith [congrArg (fun x : ℝ => x*p u) sharp_J_id]

end
end Rigidity
