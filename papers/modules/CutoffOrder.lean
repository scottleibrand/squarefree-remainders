import CutoffStatement
import Interlace
import PrefixConclusion

/-! The omission failure rate lies between two consecutive ordinary rates. -/
namespace Cutoff
open Finset Real Filter Spread PowerStatement PrefixStatement CutoffStatement
open ZeroStatement (obstructs)
open scoped Classical Topology
noncomputable section
variable {L D K r m n : ℕ} {P Q : ℕ → Prop} {a b c d : ℝ}
open NoHit (bracketed)

lemma decreasing (s : bracketed r a b) (t : bracketed (r+1) c d) :
    c ≤ a ∧ (0 < a → c < b ∧ b < a) := by
  have p := NoHit.interlace s t
  have q := (NoHit.limits_order s).2
  have one : (1:ℝ) < 2^(r+1) := one_lt_pow₀ (by norm_num) (by omega)
  have z : (0:ℝ) < 2^(r+1) := by positivity
  have h : c ≤ a := by
    by_contra! g
    have u : a-c < (a-c)/2^(r+1) := by
      rw [lt_div_iff₀ z]
      simpa only [mul_one] using mul_lt_mul_of_neg_left one (sub_neg.mpr g)
    linarith only [p,q,u]
  refine ⟨h,fun ap => ?_⟩
  have u := Stopping.strict s ap
  have v : c ≤ b := le_trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr h) z.le)) p
  have w : 0 < (a-c)/2^(r+1) := div_pos (sub_pos.mpr (v.trans_lt u)) z
  exact ⟨(lt_add_of_pos_right _ w).trans_le p,u⟩

lemma nonneg_a (s : bracketed r a b) : 0 ≤ a := by
  have cy := Representation.common_cycle 2
  refine le_trans ?_ (s 2 _ (by decide) cy).1
  exact div_nonneg (sum_nonneg (fun _ _ => nn _)) (Nat.cast_nonneg _)

lemma next (no : ¬obstructs r) : ¬obstructs (r+1) := by
  obtain ⟨_,_,_,_,s⟩ := NoHit.exists_limits r
  obtain ⟨_,_,_,_,t⟩ := NoHit.exists_limits (r+1)
  exact fun e => no ((NoHit.finite_iff s).mp
    (((NoHit.finite_iff t).mpr e).trans_le (decreasing s t).1))

lemma later (no : ¬obstructs r) (le : r ≤ m) : ¬obstructs m := by
  induction le with
  | refl => exact no
  | step _ h => exact next h

theorem endpoints : ∃ a b : ℕ → ℝ, CutoffStatement.endpoints a b := by
  choose a b ha hb ok using NoHit.exists_limits
  refine ⟨a,b,fun r => ?_⟩
  have s := ok r
  have t := ok (r+1)
  exact ⟨(Stopping.fail_pair (ha r) (hb r) s).1,hb r,nonneg_a t,
    NoHit.interlace s t,(NoHit.limits_order s).2,NoHit.finite_iff s,(decreasing s t).2⟩

#print axioms endpoints
#print axioms later

end
end Cutoff
