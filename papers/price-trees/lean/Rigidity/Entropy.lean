import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite conditional entropy and quotient tests. We work on the positive
support, so the logarithm never needs a special zero-mass convention. -/
namespace Rigidity
open Finset Real
open scoped Classical

variable {Ω : Type*} [Fintype Ω]
variable (p : Ω → ℝ) (Q R S : Ω → Ω → Prop)

noncomputable def blockMass (x : Ω) : ℝ := ∑ y, if Q x y then p y else 0

noncomputable def partitionEntropy : ℝ :=
  -∑ x, p x * Real.log (blockMass p Q x)

def joint (x y : Ω) := Q x y ∧ R x y

omit [Fintype Ω] in
theorem jointEquiv (hq : Equivalence Q) (hr : Equivalence R) :
    Equivalence (joint Q R) where
  refl x := ⟨hq.refl x,hr.refl x⟩
  symm h := ⟨hq.symm h.1,hr.symm h.2⟩
  trans h k := ⟨hq.trans h.1 k.1,hr.trans h.2 k.2⟩

theorem blockMassPos (hp : ∀ x, 0 < p x) (hq : Equivalence Q) (x : Ω) :
    0 < blockMass p Q x := by
  apply sum_pos'
  · exact fun y _ => by split <;> simp [(hp y).le]
  exact ⟨x, mem_univ _, by simp [hq.refl x, hp x]⟩

theorem blockMassEq (hq : Equivalence Q) {x y : Ω} (h : Q x y) :
    blockMass p Q x = blockMass p Q y := by
  refine sum_congr rfl fun z _ => ?_
  have he : Q x z ↔ Q y z := ⟨hq.trans (hq.symm h),hq.trans h⟩
  simp [he]

/-- For fixed y,z the simultaneous constraints Q(x,y) and S(x,z)
select at most one joint class. -/
theorem crossedClass (hp : ∀ x, 0 < p x) (hq : Equivalence Q)
    (hs : Equivalence S) (y z : Ω) :
    (∑ x, if Q x y ∧ S x z then p x / blockMass p (joint Q S) x else 0) ≤ 1 := by
  by_cases he : ∃ x, Q x y ∧ S x z
  · obtain ⟨w,hwy,hwz⟩ := he
    have hj := jointEquiv Q S hq hs
    have hw := blockMassPos p _ hp hj w
    conv_rhs => rw [← div_self hw.ne']
    change _ ≤ (∑ x, if joint Q S w x then p x else 0) / _
    rw [div_eq_mul_inv, sum_mul]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    by_cases hx : Q x y ∧ S x z
    · have hm : joint Q S w x :=
        ⟨hq.trans hwy (hq.symm hx.1),hs.trans hwz (hs.symm hx.2)⟩
      rw [ite_eq_left hx, ite_eq_left hm, blockMassEq p _ hj hm, div_eq_mul_inv]
    · have hn : ¬ joint Q S w x :=
        fun h => hx ⟨hq.trans (hq.symm h.1) hwy,hs.trans (hs.symm h.2) hwz⟩
      rw [ite_eq_right hx, ite_eq_right hn, zero_mul]
  have hn (x : Ω) : ¬ (Q x y ∧ S x z) := fun e => he ⟨x,e⟩
  simp [hn]

theorem posteriorSum (hp : ∀ x, 0 < p x) (hq : Equivalence Q)
    (hr : Equivalence R) (hs : Equivalence S) (hsr : ∀ x y, S x y → R x y) (y : Ω) :
    (∑ x, if joint Q R x y then
      p x / blockMass p (joint Q S) x * blockMass p S x else 0) ≤
          blockMass p R y := by
  calc
    _ = ∑ x, ∑ z, (if Q x y ∧ S x z then p x / blockMass p (joint Q S) x else 0) *
        (if R y z then p z else 0) := by
      refine sum_congr rfl fun x _ => ?_
      have ite_mul0 (P : Prop) [Decidable P] (a b : ℝ) :
          (if P then a*b else 0) = (if P then a else 0) * b := by
        split <;> simp
      rw [ite_mul0, show blockMass p S x = ∑ z, if S x z then p z else 0 from rfl,
        mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : S x z
      · have hs' : R x y ↔ R y z :=
          ⟨fun a => hr.trans (hr.symm a) (hsr _ _ h),
           fun a => hr.trans (hsr _ _ h) (hr.symm a)⟩
        by_cases h' : R y z <;> simp [joint,hs',h,h']
      simp [h]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by split <;> simp [(hp z).le]) (crossedClass p Q S hp hq hs y z)

theorem posteriorRatio (hp : ∀ x, 0 < p x) (hq : Equivalence Q)
    (hr : Equivalence R) (hs : Equivalence S) (hsr : ∀ x y, S x y → R x y) :
    ∑ x, p x * ((blockMass p (joint Q R) x * blockMass p S x) /
           (blockMass p (joint Q S) x * blockMass p R x)) ≤ ∑ y, p y := by
  calc
    _ = ∑ x, ∑ y, (if joint Q R x y then
      p x / blockMass p (joint Q S) x * blockMass p S x else 0) *
        (p y / blockMass p R y) := by
      refine sum_congr rfl fun x _ => ?_
      rw [show blockMass p (joint Q R) x = ∑ y, if joint Q R x y then p y else 0 from rfl,
        sum_mul, div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : joint Q R x y
      · rw [ite_eq_left h, ite_eq_left h, blockMassEq p R hr h.2]
        simp only [div_eq_mul_inv, mul_inv]
        ac_rfl
      simp [h]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      have hy := blockMassPos p R hp hr y
      refine le_trans (mul_le_mul_of_nonneg_right (posteriorSum p Q R S hp hq hr hs hsr y)
        (div_nonneg (hp y).le hy.le)) ?_
      rw [mul_div_cancel₀ _ hy.ne']


/-- Conditioning on a refinement cannot increase the entropy of Q. -/
theorem entropyConditioning (hp : ∀ x, 0 < p x) (hq : Equivalence Q)
    (hr : Equivalence R) (hs : Equivalence S) (hsr : ∀ x y, S x y → R x y) :
    partitionEntropy p (joint Q S) - partitionEntropy p S ≤
    partitionEntropy p (joint Q R) - partitionEntropy p R := by
  let ratio (x : Ω) := (blockMass p (joint Q R) x * blockMass p S x) /
    (blockMass p (joint Q S) x * blockMass p R x)
  have hsum : ∑ x, p x * log (ratio x) ≤ 0 := by
    calc
      _ ≤ ∑ x, p x * (ratio x - 1) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x).le
        have h1 := blockMassPos p _ hp (jointEquiv Q R hq hr) x
        have h2 := blockMassPos p _ hp (jointEquiv Q S hq hs) x
        have h3 := blockMassPos p _ hp hr x
        have h4 := blockMassPos p _ hp hs x
        exact log_le_sub_one_of_pos (by unfold ratio; positivity)
      _ ≤ 0 := by
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib]
        exact sub_nonpos.mpr (posteriorRatio p Q R S hp hq hr hs hsr)
  have eq (x : Ω) : p x * log (ratio x) =
      (p x * log (blockMass p (joint Q R) x) + p x * log (blockMass p S x)) -
      (p x * log (blockMass p (joint Q S) x) + p x * log (blockMass p R x)) := by
    have h1 := blockMassPos p _ hp (jointEquiv Q R hq hr) x
    have h2 := blockMassPos p _ hp (jointEquiv Q S hq hs) x
    have h3 := blockMassPos p _ hp hr x
    have h4 := blockMassPos p _ hp hs x
    unfold ratio
    rw [log_div (by positivity) (by positivity), log_mul h1.ne' h4.ne',
      log_mul h2.ne' h3.ne', mul_sub, mul_add, mul_add]
  simp_rw [eq] at hsum
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib] at hsum
  unfold partitionEntropy
  linarith

/-- Reveal coordinates from last to first. At a missing pivot, the
quotient together with the suffix determines the new coordinate.
At every other step use conditional monotonicity. -/
theorem quotientChain (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hq : Equivalence Q) (n : ℕ) (A : ℕ → Ω → Ω → Prop)
    (ha : ∀ i, Equivalence (A i)) (h0 : ∀ x y, A 0 x y)
    (hn : ∀ x y, A n x y → Q x y) (refineA : ∀ i x y, A (i+1) x y → A i x y)
    (missing : ℕ → Prop) [DecidablePred missing]
    (reveal : ∀ i, missing i → ∀ x y, Q x y → A i x y → A (i+1) x y) :
    (∑ i ∈ range n, if missing i then
      partitionEntropy p (A (i+1)) - partitionEntropy p (A i) else 0) ≤
      partitionEntropy p Q := by
  let f (i : ℕ) := partitionEntropy p (joint Q (A i)) - partitionEntropy p (A i)
  have hf0 : f 0 = partitionEntropy p Q := by
    have he : joint Q (A 0) = Q := by
      funext x y
      simp [joint,h0]
    simp [f, he, partitionEntropy, blockMass, h0, hp1]
  have hfn : f n = 0 := by
    have he : joint Q (A n) = A n := by
      funext x y
      exact propext ⟨fun h => h.2,fun h => ⟨hn _ _ h,h⟩⟩
    simp [f, he]
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      split
      · rename_i hi
        have he : joint Q (A i) = joint Q (A (i+1)) := by
          funext x y
          exact propext ⟨fun h => ⟨h.1,reveal i hi x y h.1 h.2⟩,
            fun h => ⟨h.1, refineA i x y h.2⟩⟩
        unfold f
        rw [he]
        linarith
      · exact sub_nonneg.mpr
          (entropyConditioning p Q _ _ hp hq (ha i) (ha (i+1)) (refineA i))
    _ = _ := by rw [sum_range_sub', hf0, hfn, sub_zero]

omit [Fintype Ω] in
theorem missingReveals (n : ℕ) (d : Ω → ℕ → ℚ) (U : Set (ℕ → ℚ))
    (noPivot : ¬ ∃ x ∈ U, x n ≠ 0 ∧ ∀ k, n < k → x k = 0)
    {u v : Ω} (hu : (fun j => d u j - d v j) ∈ U)
    (suffix : ∀ k, n < k → d u k = d v k) :
    d u n = d v n := by
  by_contra h
  exact noPivot ⟨_,hu,sub_ne_zero.mpr h, fun k hk => sub_eq_zero.mpr (suffix k hk)⟩

end Rigidity
