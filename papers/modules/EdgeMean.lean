import EdgeLocal
import PrimeLawConclusion

/-! The one-omission comparison is a convex average. A central comparison with a fixed sieve has no exceptional inputs. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open Terminal ScreenStatement

lemma mean (fit : k+r ≤ h) (lo : 2^h ≤ n) (hp : k < h) (x z : ℝ)
    (each : ∀ s ∈ layer h (k+r), |model B T r (target B n s)-z| ≤ x) :
    |predict B T h k r n-z| ≤ x := by
  have vp : 0 < size (viable h k n) := by
    rw [size]
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.choose_pos hp.le)
      (show 0 < h-k by omega)).trans_le (floor_count (by omega : 0 < h) lo)))
  have sum := partition (F:= viable h k n) (filter_subset ..) fit
  rw [predict,div_sub' vp.ne',abs_div,abs_of_pos vp,div_le_iff₀ vp]
  unfold mix
  rw [mul_comm _ z,← sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro s m
  rw [← sub_mul,abs_mul,abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_right (each s m) (size_nonneg _)

def clear : Event := fun flags => ∀ p, ¬flags p

lemma clear_eq (B k n : ℕ) :
    sampleRate (PrimeLawStatement.clip B clear) k n = truncated B k n := by
  have z : PrimeLawStatement.clip B clear = fun y => ∀ p ≤ B, ¬hits y p := by
    funext y
    simp [PrimeLawStatement.clip,clear]
  rw [z];rfl

lemma expected_eq (B : ℕ) : PrimeLawStatement.model B clear = expected B := by
  have m : 0 < (PrimeLawStatement.period B:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have eq : PrimeLawStatement.test B clear = fun t =>
      ¬PrimeLawStatement.test B (PrimeLawStatement.alarm 0) t := by
    ext t
    refine ⟨fun a ⟨p,_,b⟩ => a p b,fun a p b => a ⟨p,?_,b⟩⟩
    exact lt_trans (by decide : 0 < 2) (PrimeLaw.member.mp b.1).1
  have sum : PrimeLawStatement.model B (PrimeLawStatement.alarm 0) +
      PrimeLawStatement.model B clear = 1 := by
    rw [PrimeLawStatement.model,PrimeLawStatement.model,eq,← add_div,← Nat.cast_add,
      card_filter_add_card_filter_not,card_univ,ZMod.card,div_self m.ne']
  have a := (PrimeLaw.finite_error (Nat.zero_le B)).1
  have b : PrimeLawStatement.retain 0 = 1 := by
    simp [PrimeLawStatement.retain,PrimeLawStatement.roster]
  have c : PrimeLawStatement.retain B = expected B := PrimeLaw.prod_eq B
  rw [b,c,div_one] at a
  linarith only [a,sum]

def estimate (B T k n : ℕ) :=
  if 2*k ≤ H n then model B T k n else predict B T (H n) k (H n-k-1) n

lemma interior (cy : cycle B T) (ep : 0 < η) :
    ∃ J, ∀ n, Odd n → ∀ k, J ≤ k → k+J ≤ H n →
      |truncated B k n-estimate B T k n| ≤ η := by
  have dp : 0 < η/2 := by positivity
  obtain ⟨K,_,fixed⟩ := PrimeLaw.local_law B _ dp
  obtain ⟨j,p⟩ := finite_mix B dp
  have ok (r y : ℕ) (gt : j ≤ r) : |model B T r y-expected B| ≤ η/2 := by
    rw [independent cy (common_cycle B)]
    exact p r gt y
  refine ⟨K+j+1,fun n odd k a b => ?_⟩
  have x := (fixed k n odd.pos (by omega) (by omega)).2 clear
  rw [clear_eq,expected_eq] at x
  have y : |estimate B T k n-expected B| ≤ η/2 := by
    unfold estimate
    split
    · exact ok k n (by omega)
    exact mean (h:=H n) (k:=k) (r:=H n-k-1) (by omega) (Nat.pow_log_le_self 2 odd.pos.ne') (by omega) _ _
      (fun _ _ => ok _ _ (by omega))
  rw [abs_sub_comm] at y
  exact (abs_sub_le _ _ _).trans ((add_le_add x y).trans_eq (by ring))

#print axioms mean
#print axioms expected_eq
#print axioms interior
end
end EdgeLaw
