import DyadicParents

/-! Replace the true weights by uniform weights on those positions whose omission alone buys positivity. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

def guess (B T h r i : ℕ) :=
  (∑ a ∈ starts h i, mark B T h r i a) / width h i

def baseMass (h r i a : ℕ) := if i < 2^a then (h.choose r:ℝ) else 0

lemma guess_range (tp : 0 < T) (lt : i < 2^h) (B r : ℕ) :
    0 ≤ guess B T h r i ∧ guess B T h r i ≤ 1 := by
  have u (a : ℕ) : 0 ≤ mark B T h r i a ∧ mark B T h r i a ≤ 1 := model_range tp ..
  rw [guess]
  refine ⟨div_nonneg (sum_nonneg (fun a _ => (u a).1)) (start_pos lt).le,
    (div_le_one (start_pos lt)).mpr ?_⟩
  exact (sum_le_sum (fun a _ => (u a).2)).trans_eq (by rw [sum_scale,_root_.mul_one,width])

lemma center (lt : i < 2^h) (B T r : ℕ) :
    ∑ a ∈ range (h+1), (mark B T h r i a - guess B T h r i) * baseMass h r i a = 0 := by
  have eq (a : ℕ) : (mark B T h r i a - guess B T h r i) * baseMass h r i a =
      if i < 2^a then (mark B T h r i a - guess B T h r i) * (h.choose r:ℝ) else 0 := by
    rw [baseMass,mul_ite,mul_zero]
  simp_rw [eq]
  rw [← sum_filter,← sum_mul,sum_sub_distrib,sum_scale]
  change ((∑ a ∈ starts h i, mark B T h r i a) - width h i * guess B T h r i)*_ = 0
  rw [guess,mul_div_cancel₀ _ (start_pos lt).ne',sub_self,zero_mul]

lemma bill (eq : h = k+r) (i : ℕ) :
    ∑ a ∈ range (h+1), |mass h k i a - baseMass h r i a| =
      volume h k i - width h i * h.choose k + 2 * shortfall h r i := by
  have sym : h.choose r = h.choose k := Nat.choose_symm_of_eq_add (by omega)
  have e (a : ℕ) (ha : a ∈ range (h+1)) :
      |mass h k i a - baseMass h r i a| = mass h k i a -
        (if i < 2^a then (h.choose k:ℝ) else 0) +
        2*(if i < 2^a then ((h.choose r:ℝ)-a.choose r) else 0) := by
    rw [baseMass]
    by_cases l : i < 2^a
    · have le : (a.choose r:ℝ) ≤ h.choose r :=
        Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.le_of_lt_succ (mem_range.mp ha)))
      rw [full_mass eq (mem_filter.mpr ⟨ha,l⟩ : a ∈ starts h i),ite_eq_left l,ite_eq_left l,
        ite_eq_left l,abs_of_nonpos (sub_nonpos.mpr le),sym]
      ring
    rw [ite_eq_right l,ite_eq_right l,ite_eq_right l,sub_zero,abs_of_nonneg (show 0 ≤ mass h k i a from size_nonneg _)]
    ring
  rw [sum_congr rfl e,sum_add_distrib,sum_sub_distrib,volume_sum eq,← sum_filter,
    sum_scale,← mul_sum,← sum_filter]
  rfl

lemma guess_error (eq : h = k+r) (tp : 0 < T) (lt : i < 2^h) (B : ℕ) :
    |EdgeLaw.predict B T (h+1) k r (input h i) - guess B T h r i| * (h.choose k:ℝ) ≤
      volume h k i - width h i * h.choose k + 2 * shortfall h r i := by
  obtain ⟨p,v⟩ := vol_pos lt (show k ≤ h by omega)
  have vp := p.trans_le v
  refine (mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans ?_
  rw [predict_sum eq,div_sub' vp.ne',abs_div,abs_of_pos vp,div_mul_cancel₀ _ vp.ne',
    ← bill eq]
  let f a := mark B T h r i a - guess B T h r i
  have id :
      (∑ a ∈ range (h+1), mark B T h r i a * mass h k i a) - guess B T h r i * volume h k i =
      ∑ a ∈ range (h+1), f a * (mass h k i a - baseMass h r i a) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    have z : ∑ a ∈ range (h+1), f a * baseMass h r i a = 0 := center lt B T r
    rw [z,sub_zero,← volume_sum eq,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => (sub_mul ..).symm
  rw [_root_.mul_comm (volume h k i),id]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro a _
  have g := guess_range tp lt B r
  have u : 0 ≤ mark B T h r i a ∧ mark B T h r i a ≤ 1 := model_range tp ..
  have l : |f a| ≤ 1 := by unfold f;rw [abs_le];constructor <;> linarith only [g.1,g.2,u.1,u.2]
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) l

#print axioms guess_error

end
end DyadicEdge
