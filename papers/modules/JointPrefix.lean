import JointTuples

/-! For each long prefix, bound the mass of the remaining suffix.
Only positive residuals can contribute. Even when the residual shrinks
sharply, every successful extension fits its own binary height. -/
namespace JointCounts
open Finset Spread Representation PowerCounts
open scoped Classical
noncomputable section
variable {H B r j n : ℕ} {u v : List ℕ} {δ : ℝ}

lemma fits (h : loss B n v) (hv : v ∈ tuples H j) :
    v ∈ tuples (Nat.log 2 n) j := by
  obtain ⟨len,sub⟩ := mem_tuples.mp hv
  refine mem_tuples.mpr ⟨len,fun i hi => ⟨(sub i hi).1,?_⟩⟩
  have le : 2^i ≤ shift v := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact Nat.le_log_of_pow_le (by decide) (le.trans h.2.1.le)

lemma delta (B n : ℕ) (v : List ℕ) :
    flag (loss B n v) ≤ flag (safe B n v) - flag (represents n v) := by
  by_cases ok : represents n v
  · have nohit : ¬ loss B n v := fun b => b.2.2.2 ok.2.2
    rw [no nohit,yes (safe_of_rep ok B),yes ok,sub_self]
  rw [no ok,sub_zero]
  by_cases hit : loss B n v
  · rw [yes hit,yes hit.2.2.1]
  rw [no hit]
  exact nn _

lemma suffix_loss (B j n : ℕ) : total (Nat.log 2 n) j (loss B n) ≤ lost B j n := by
  unfold lost total
  rw [← sum_sub_distrib]
  exact sum_le_sum fun v _ => delta B n v

def row (B H j n : ℕ) (u : List ℕ) :=
  ∑ v ∈ tuples H j, flag (loss B n (u++v))

lemma only_fitting (B H j n : ℕ) (u : List ℕ) (le : Nat.log 2 n ≤ H) :
    row B H j n u ≤ lost B j (n-shift u) := by
  have h := (Nat.log_mono_right (b:=2) (Nat.sub_le n (shift u))).trans le
  have eq : row B H j n u =
      ∑ v ∈ tuples (Nat.log 2 (n-shift u)) j, flag (loss B n (u++v)) := by
    symm
    apply sum_subset (tuples_mono h j)
    intro v hv out
    exact no (fun bad => out (fits (loss_after bad).2 hv))
  rw [eq]
  refine le_trans ?_ (suffix_loss B j (n-shift u))
  apply sum_le_sum
  intro v _
  by_cases h : loss B n (u++v)
  · rw [yes h,yes (loss_after h).2]
  rw [no h]
  exact nn _

lemma per_prefix (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = H)
    (hu : u ∈ draws H r) (B j : ℕ) :
    row B H j n u ≤ (δ+flag (shiftedBad (atypical B j δ) n u))*(H:ℝ)^j := by
  by_cases lt : shift u < n
  · by_cases e : shiftedBad (atypical B j δ) n u
    · rw [yes e]
      exact (total_high H j (fun v => loss B n (u++v))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have small : lost B j (n-shift u) ≤ δ*(Nat.log 2 (n-shift u):ℝ)^j :=
      le_of_not_gt fun bad => e ⟨lt,Nat.Odd.sub_even lt.le odd
        (size_shift (draw_mem.mp hu).1).2,bad⟩
    rw [no e,add_zero]
    have le := (Nat.log_mono_right (b:=2) (Nat.sub_le n (shift u))).trans_eq eq
    exact (only_fitting B H j n u eq.le).trans (small.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _) dp.le))
  have zero : row B H j n u = 0 :=
    sum_eq_zero fun _ _ => no (fun h => lt (loss_after h).1)
  rw [zero]
  exact mul_nonneg (add_nonneg dp.le (nn _)) (by positivity)

theorem sum_loss (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = H)
    (cap : r ≤ H) (few : ¬ frequent (atypical B j δ) δ n) :
    total H (r+j) (loss B n) ≤ 2*δ*(PowerCounts.volume H r*(H:ℝ)^j) := by
  have h : load (atypical B j δ) H r n ≤ δ*PowerCounts.volume H r := by
    rw [← eq]
    exact le_of_not_gt (fun bad => few ⟨r,by rwa [eq],bad⟩)
  rw [split_total H r j (loss B n) (fun _ h => h.1)]
  refine (sum_le_sum (fun _ hs => per_prefix dp odd eq hs B j)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_scale,draw_size,← mul_assoc (2*δ)]
  unfold load at h
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)

#print axioms sum_loss
end
end JointCounts
