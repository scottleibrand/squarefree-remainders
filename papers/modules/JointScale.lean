import JointMatch

/-! The probability of a good set conditional on eligibility is close to
the old normalization when the exact number of powers is fixed. -/
namespace JointCounts
open PowerCounts AllMultipleQuestion Representation
open scoped Classical
noncomputable section
variable {k n : ℕ} {η : ℝ}

theorem scaling (np : 0 < n) (kp : 0 < k) (big : k+2 < Nat.log 2 n)
    (cap : (k:ℝ)*(k+2) ≤ η*Nat.log 2 n) :
    0 < admissible k n ∧ |frequency k n - proportion k n| ≤ η := by
  let d := dimension k n
  let m := core n
  let H := Nat.log 2 n
  let h := Nat.log 2 m
  have dk : d ≤ k := by unfold d dimension;split <;> omega
  obtain ⟨_,le,up⟩ := lengths np
  change h ≤ H at le
  change H ≤ h+2 at up
  change k+2 < H at big
  have hh : 0 < h := by omega
  have dh : 0 < h-d := by omega
  have hm : 2^h ≤ m := Nat.pow_log_le_self 2 (cases_core np).1.pos.ne'
  obtain ⟨low,hi⟩ := size_bounds hh hm d
  obtain ⟨w,v⟩ := reduced_counts np kp
  rw [← v] at low hi
  have pos : 0 < d.factorial*admissible k n := (pow_pos dh d).trans_le low
  have sh : success k n ≤ admissible k n := by
    rw [w,v]
    exact Finset.card_filter_le _ _
  refine ⟨Nat.pos_of_mul_pos_left pos,?_⟩
  let U := d.factorial*admissible k n
  let A := d.factorial*success k n
  have c : (d:ℝ)*((H:ℝ)-(h-d:ℕ)) ≤ η*H := by
    have lc : (H:ℝ) ≤ (k+2:ℝ)+(↑(h-d:ℕ):ℝ) := by
      exact_mod_cast (show H ≤ k+2+(h-d) by omega)
    exact (mul_le_mul (Nat.cast_le.mpr dk) (sub_le_iff_le_add.mpr lc)
      (sub_nonneg.mpr (by exact_mod_cast show h-d ≤ H by omega))
      (by positivity)).trans cap
  have bigH : 0 < H := by omega
  have trim : (H:ℝ)^d-(U:ℝ) ≤ η*(H:ℝ)^d := by
    refine le_trans (sub_le_sub_left ?_ _) (cutoff_cost bigH c)
    exact_mod_cast low
  have hu : (U:ℝ) ≤ (H:ℝ)^d := by
    exact_mod_cast hi.trans (Nat.pow_le_pow_left le d)
  have au : (A:ℝ) ≤ U := by exact_mod_cast Nat.mul_le_mul_left d.factorial sh
  have eq : proportion k n = (A:ℝ)/U := by
    unfold proportion A U
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]
  rw [eq,frequency,exact]
  change |(d.factorial:ℝ) * success k n / (H:ℝ)^d - (A:ℝ)/U| ≤ η
  rw [← Nat.cast_mul]
  exact denominator (by positivity) (by exact_mod_cast pos) hu (by positivity) au trim

def misses (η : ℝ) (k n : ℕ) :=
  admissible k n = 0 ∨ η < |proportion k n - profile k n|

theorem fixed (kp : 0 < k) (ep : 0 < η)
    (few : negligible (fun n => η/2 < |frequency k n - profile k n|)) :
    negligible (misses η k) := by
  obtain ⟨j,f⟩ := exists_nat_gt ((k:ℝ)*(k+2)/(η/2))
  refine combine (N:=2^(j+k+3)) few few ?_
  intro n big fail
  have h := Nat.le_log_of_pow_le (by decide) big
  have b : 0 < n := (by positivity : 0 < 2^(j+k+3)).trans_le big
  have cost : (k:ℝ)*(k+2) ≤ η/2*Nat.log 2 n := by
    rw [mul_comm (η/2),← div_le_iff₀ (by positivity)]
    exact f.le.trans (by exact_mod_cast (show j ≤ Nat.log 2 n by omega))
  obtain ⟨pos,e⟩ := scaling b kp (by omega) cost
  refine Or.inl ?_
  by_contra! ok
  rw [abs_sub_comm] at e
  exact fail.elim pos.ne' (not_lt.mpr ((abs_sub_le _ _ _).trans
    ((add_le_add e ok).trans (by linarith))))

#print axioms scaling
#print axioms fixed
end
end JointCounts
