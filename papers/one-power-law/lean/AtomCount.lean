import AtomBasic

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {m : ℕ}

lemma total_hits (bp : 0 < B) (up : ∀ n ∈ S, n ≤ X) (w : List ℕ) :
    ∑ n ∈ S, flag (struckAt B n w) ≤ X * (1/(B:ℝ)) := by
  rw [flag_sum,size]
  exact largeOne (t:=shift w) bp
    (fun n hn => ⟨up n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)

theorem basic_charge (dp : 0 < δ) (per : cycle B T)
    (prep : Ready m T 0 (Nat.log 2 n) δ)
    (lo : a ≤ Nat.log 2 n) (hi : Nat.log 2 n ≤ 4*a)
    (bad : deviate B T (m+1) δ n) :
    δ*((4*a:ℕ):ℝ)^(m+1) ≤ (8:ℝ)^(m+1) * largeHits B (4*a) (m+1) n := by
  let L := cutLength m T (Nat.log 2 n)
  have miss : δ*(L:ℝ)^(m+1) < largeHits B L (m+1) n :=
    lt_of_not_ge fun bd => bad.2.not_ge (basic_accuracy dp per bad.1 prep bd)
  have le : L ≤ 4*a := (cut_small ..).trans hi
  have up : largeHits B L (m+1) n ≤ largeHits B (4*a) (m+1) n :=
    sum_le_sum_of_subset_of_nonneg (tuples_mono le _) (fun _ _ _ => nn _)
  have bd : ((4*a:ℕ):ℝ) ≤ 8*(L:ℝ) := by
    have half : Nat.log 2 n + 1 ≤ 2*L := prep.twice
    exact_mod_cast (show 4*a ≤ 8*L by omega)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bd (m+1)) dp.le)
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (miss.le.trans up) (by positivity)

theorem basic_transfer (bp : 0 < B) (dp : 0 < δ) (per : cycle B T)
    (ap : 0 < a) (prep : ∀ j ≥ a, Ready m T 0 j δ)
    (up : ∀ n ∈ S, n ≤ X) (le : X ≤ 2^(4*a))
    (large : ∀ n ∈ S, 2^a < n) (bad : ∀ n ∈ S, deviate B T (m+1) δ n) :
    size S ≤ (8:ℝ)^(m+1)/δ*(X*(1/(B:ℝ))) := by
  have lo (n) (hn : n ∈ S) := Nat.le_log_of_pow_le (by decide : 1 < 2) (large n hn).le
  have hi (n) (hn : n ∈ S) : Nat.log 2 n ≤ 4*a := by
    apply (Nat.log_mono_right ((up n hn).trans le)).trans
    rw [Nat.log_pow (by decide : 1 < 2)]
  have h := sum_le_sum (s:=S) fun n hn =>
    basic_charge dp per (prep _ (lo n hn)) (lo n hn) (hi n hn) (bad n hn)
  unfold largeHits at h
  rw [sum_scale,← mul_sum,sum_comm] at h
  have c := (sum_le_sum (s:=tuples (4*a) (m+1)) fun w _ => total_hits bp up w)
  rw [sum_scale,tuples_size] at c
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ*((4*a:ℕ):ℝ)^(m+1))
  exact h.trans ((mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (by field_simp))

end
end LocalLaw
