import ScreenOrders

/-! The prefix translation pays for the whole event, regardless of
how many smaller prime squares also divide the same value. -/
namespace Screen
open Finset Spread Representation ScreenStatement PowerCounts Filter
open scoped Classical
noncomputable section
variable {h B k j r R n : ℕ} {u v : List ℕ} {δ : ℝ}

def poor (B j : ℕ) (δ : ℝ) (n : ℕ) :=
  Odd n ∧ δ*(Nat.log 2 n:ℝ)^j < total (Nat.log 2 n) j (down B n)

lemma poor_few (t : Tail r B δ) (b : 2 ≤ B) (rp : 0 < R) (sm : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (pos : 0 < r) : negligible (poor B (r+1) (11*δ)) := by
  obtain ⟨J,a⟩ := eventually_atTop.mp (eventually_ready (by decide : 0 < 1) dp r R)
  have z := sparse dp B r pos
  refine combine (N:=2^J) z z ?_
  rintro n big ⟨odd,bad⟩
  refine Or.inl (by_contradiction fun ok => bad.not_ge ?_)
  exact gain t b rp sm dp odd.pos (a _ (Nat.le_log_of_pow_le (by decide) big)) ok

lemma after (ok : down B n (u++v)) : shift u < n ∧ down B (n-shift u) v := by
  obtain ⟨nd,lt,z⟩ := ok
  have eq : shift (u++v) = shift u+shift v := by simp [shift]
  rw [eq] at lt z
  exact ⟨by omega,(List.nodup_append.mp nd).2.1,by omega,by rwa [Nat.sub_sub]⟩

lemma fits (z : down B n v) (hv : v ∈ tuples h j) : v ∈ tuples (Nat.log 2 n) j := by
  obtain ⟨len,sub⟩ := mem_tuples.mp hv
  refine mem_tuples.mpr ⟨len,fun i hi => ⟨(sub i hi).1,?_⟩⟩
  have le : 2^i ≤ shift v := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact Nat.le_log_of_pow_le (by decide) (le.trans z.2.1.le)

def row (B h j n : ℕ) (u : List ℕ) :=
  ∑ v ∈ tuples h j, flag (down B n (u++v))

lemma row_le (B j n : ℕ) (u : List ℕ) (le : Nat.log 2 n ≤ h) :
    row B h j n u ≤ total (Nat.log 2 (n-shift u)) j (down B (n-shift u)) := by
  have l := (Nat.log_mono_right (b:=2) (Nat.sub_le n (shift u))).trans le
  have eq : row B h j n u =
      ∑ v ∈ tuples (Nat.log 2 (n-shift u)) j, flag (down B n (u++v)) := by
    symm
    apply sum_subset (tuples_mono l j)
    intro v hv out
    exact no (fun z => out (fits (after z).2 hv))
  rw [eq]
  apply sum_le_sum
  intro v _
  by_cases z : down B n (u++v)
  · rw [yes z,yes (after z).2]
  rw [no z]
  exact nn _

lemma each (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = h)
    (hu : u ∈ draws h r) (B j : ℕ) :
    row B h j n u ≤ (δ+flag (shiftedBad (poor B j δ) n u))*(h:ℝ)^j := by
  by_cases lt : shift u < n
  · by_cases e : shiftedBad (poor B j δ) n u
    · rw [yes e]
      exact (total_high h j (fun v => down B n (u++v))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have small : total (Nat.log 2 (n-shift u)) j (down B (n-shift u)) ≤
        δ*(Nat.log 2 (n-shift u):ℝ)^j :=
      le_of_not_gt fun bad => e ⟨lt,Nat.Odd.sub_even lt.le odd
        (size_shift (draw_mem.mp hu).1).2,bad⟩
    rw [no e,add_zero]
    have le := (Nat.log_mono_right (b:=2) (Nat.sub_le n (shift u))).trans_eq eq
    exact (row_le B j n u eq.le).trans (small.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _) dp.le))
  have zero : row B h j n u = 0 := sum_eq_zero fun _ _ => no (fun z => lt (after z).1)
  rw [zero]
  exact mul_nonneg (add_nonneg dp.le (nn _)) (by positivity)

lemma all_prefixes (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = h)
    (cap : r ≤ h) (few : ¬ frequent (poor B j δ) δ n) :
    total h (r+j) (down B n) ≤ 2*δ*(volume h r*(h:ℝ)^j) := by
  have a : load (poor B j δ) h r n ≤ δ*volume h r := by
    rw [← eq]
    exact le_of_not_gt (fun bad => few ⟨r,by rwa [eq],bad⟩)
  rw [split_total h r j (down B n) (fun _ z => z.1)]
  refine (sum_le_sum (fun _ hs => each dp odd eq hs B j)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_scale,draw_size,← mul_assoc (2*δ)]
  unfold load at a
  exact mul_le_mul_of_nonneg_right (by linarith only [a]) (by positivity)

#print axioms poor_few
#print axioms all_prefixes
end
end Screen
