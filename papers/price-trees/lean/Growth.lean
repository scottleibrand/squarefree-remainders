import Spine
import Sensitivity

/-! Geometric prices bound every path. -/
namespace Ties
open Finset Real
noncomputable section

structure Growth (p : Word → ℝ) : Prop where
  pos : ∀ w, 0 < p w
  lower : ∀ w b, p w ≤ 2/5 * p (w++[b])
  upper : ∀ w b, p (w++[b]) ≤ 5*p w

def bonus (p : Word → ℝ) (w : Word) : ℝ :=
  if w = [] then 0 else log 2 * p w.dropLast

lemma bonus_child (p : Word → ℝ) (w : Word) (b : Bool) :
    bonus p (w++[b]) = log 2 * p w := by simp [bonus]

variable {p : Word → ℝ} {w j : Word} {n k : ℕ}

namespace Growth
variable (H : Growth p)
include H

theorem stretch (w j : Word) : p w ≤ (2/5)^j.length * p (w++j) ∧
    p (w++j) ≤ 5^j.length * p w := by
  induction j generalizing w with
  | nil => simp
  | cons b j ih =>
    obtain ⟨a,c⟩ := ih (w++[b])
    simp only [List.append_assoc,List.singleton_append] at a c
    rw [List.length_cons,pow_succ',pow_succ,mul_assoc,mul_assoc ((5:ℝ)^j.length)]
    exact ⟨(H.lower w b).trans (mul_le_mul_of_nonneg_left a (by norm_num)),
      c.trans (mul_le_mul_of_nonneg_left (H.upper w b) (by positivity))⟩

theorem mono (e : w <+: j) : p w ≤ p j := by
  obtain ⟨a,rfl⟩ := e
  apply (H.stretch w a).1.trans
  exact (mul_le_of_le_one_left (H.pos _).le (pow_le_one₀ (by norm_num) (by norm_num)))

theorem strict (e : earlier w j) : p w < p j := by
  obtain ⟨⟨a,rfl⟩,ne⟩ := earlier_iff.mp e
  cases a with
  | nil => simp at ne
  | cons b a =>
    have h : w++[b] <+: w++b::a := by simp
    linarith [H.lower w b,H.pos w,H.mono h]

theorem range (e : j ∈ ball w n) : p j ≤ 5^n * p w := by
  obtain ⟨⟨a,rfl⟩,l⟩ := ball_mem.mp e
  rw [List.length_append] at l
  exact (H.stretch w a).2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (H.pos w).le)

theorem price_sum (w : Word) : part p w 0 w.length ≤ 2/3 * p w := by
  induction w using List.reverseRecOn with
  | nil => simpa [part] using (mul_pos (by norm_num : (0:ℝ)<2/3) (H.pos [])).le
  | append_singleton w b ih =>
    rw [List.length_append,List.length_singleton,part,sum_Ico_succ_top (Nat.zero_le _)]
    have e : (∑ i ∈ Ico 0 w.length, p ((w++[b]).take i)) = part p w 0 w.length := by
      apply sum_congr rfl
      intro i hi
      rw [List.take_append_of_le_length (mem_Ico.mp hi).2.le]
    rw [e,List.take_append_of_le_length le_rfl,List.take_length]
    linarith [H.lower w b]

theorem segment_sum (w : Word) (k : ℕ) : part p w k w.length ≤ 2/3*p w := by
  refine le_trans ?_ (H.price_sum w)
  exact sum_le_sum_of_subset_of_nonneg
    (fun i e => mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp e).2⟩) (fun _ _ _ => (H.pos _).le)

theorem bonus_limits (w : Word) : 0 ≤ bonus p w ∧ bonus p w ≤ 2/5*p w*log 2 := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  cases w using List.reverseRecOn with
  | nil => simp only [bonus,ite_true]; exact ⟨le_rfl,by have := H.pos []; positivity⟩
  | append_singleton w b =>
    rw [bonus_child,mul_comm (log 2)]
    exact ⟨(mul_pos (H.pos _) pos).le,mul_le_mul_of_nonneg_right (H.lower w b) pos.le⟩

theorem bonus_tangent {f : Word → ℝ} (hf : ∀ u, |f u| ≤ p u) (w : Word) :
    |bonus f w| ≤ p w := by
  cases w using List.reverseRecOn with
  | nil => simpa [bonus] using (H.pos []).le
  | append_singleton w b =>
    rw [bonus_child,abs_mul,abs_of_pos (log_pos (by norm_num : (1:ℝ)<2))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [log_two_lt_d9])).trans
      ((hf w).trans (H.mono (List.prefix_append w [b])))

end Growth

#print axioms Growth.stretch
#print axioms Growth.price_sum
end
end Ties
