import RepresentationTuples

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! All coordinates use the same positive exponent interval here. -/
def atomCount (q L j : ℕ) (z : Sq q) :=
  ∑ w ∈ tuples L j, flag ((shift w:Sq q) = z)

lemma atomCount_step (q L j : ℕ) (z : Sq q) :
    atomCount q L (j+1) z = ∑ i ∈ range L, atomCount q L j (z - key q L 0 i) := by
  rw [atomCount,tuples_sum]
  apply sum_congr rfl
  intro i _
  unfold atomCount
  apply sum_congr rfl
  intro w _
  rw [shift_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,key,bit,zero_mul,zero_add,eq_sub_iff_add_eq,add_comm]

lemma atomCount_extra {C : ℝ} (hi : j ≤ m) (bd : ∀ z, atomCount q L j z ≤ (L:ℝ)^j * C) :
    ∀ z, atomCount q L m z ≤ (L:ℝ)^m * C := by
  induction m, hi using Nat.le_induction with
  | base => exact bd
  | succ k _ ih =>
    intro z
    rw [atomCount_step]
    exact (sum_le_sum (fun i _ => ih (z - key q L 0 i))).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← pow_succ'])


lemma atoms [Fact q.Prime] (h : exceptional q) (L j : ℕ) (z : Sq q) :
    atomCount q L j z ≤ ((L:ℝ)+ord q)^j * walk (law q) j z := by
  induction j generalizing z with
  | zero => simp [atomCount,tuples,walk,atom]
  | succ j ih =>
    rw [atomCount_step]
    apply le_trans (sum_le_sum (fun i _ => ih (z - key q L 0 i)))
    rw [← mul_sum,pow_succ ((L:ℝ)+ord q) j,mul_assoc,walk]
    exact mul_le_mul_of_nonneg_left (rotate h L 0 z _ ((prob h).walk j).pos)
      (by positivity)


theorem atom_bound (many : r ≤ m) (h : exceptional q) (flat : high r q)
    (hi : ord q ≤ L) (x : Sq q) :
    atomCount q L m x ≤ (L:ℝ)^m * ((2:ℝ)^r * bound q) := by
  let _ : Fact q.Prime := ⟨h.1.1⟩
  refine atomCount_extra many ?_ x
  intro y
  have d : (L:ℝ)+ord q ≤ 2*L := by linarith [Nat.cast_le (α:=ℝ) |>.mpr hi]
  refine (atoms h L r y).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) d r)
    (flat inferInstance y) (((prob h).walk r).pos _) (by positivity)).trans_eq ?_)
  rw [mul_pow]
  ring

theorem charge (many : r ≤ m) (h : exceptional q) (flat : high r q)
    (hi : ord q ≤ L) (legal : ∀ w ∈ tuples L m, shift w ≤ n) :
    ∑ w ∈ tuples L m, debit q (n-shift w) ≤ (L:ℝ)^m * ((2:ℝ)^r * bound q) := by
  have tp : (0:ℝ) < ord q := by exact_mod_cast pos h
  unfold debit
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ tp]
  apply le_trans (sum_le_sum (fun w hw => sum_live (w:=w) q (legal w hw)))
  rw [sum_comm]
  apply (sum_le_sum (fun x _ => atom_bound many h flat hi ((n:Sq q)-x))).trans
  rw [sum_scale,size,card_powers h,mul_comm]

end
end Representation
