import SpreadGrid

/-! The expected contribution of a prime to the reciprocal-order
mass. A short order gives few possible residues of the target. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders ShiftGap.Rankin
open scoped Classical
noncomputable section
variable {q L r m B n : ℕ}

lemma cropped {x y : ℝ} (xp : 0 < x) (yp : 0 ≤ y) (le : 2*m*y ≤ x) :
    (x+y)^m ≤ 2*x^m := by
  have pos : 0 < x+y := by linarith
  have u : -2 ≤ -(y/(x+y)) := by rw [le_neg,div_le_iff₀ pos];linarith
  have t := one_add_mul_le_pow u m
  rw [show 1 + -(y/(x+y)) = x/(x+y) by field_simp;ring,div_pow] at t
  have h : 1/2 ≤ 1 + (m:ℝ) * -(y/(x+y)) := by
    rw [mul_neg,← mul_div_assoc]
    have hi : m*y/(x+y) ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    linarith
  linarith only [(le_div_iff₀ (by positivity)).mp (h.trans t)]

theorem bound_bucket (p : Plan r m B) (len : 2*m*B ≤ L)
    (h : exceptional q) (hi : ord q ≤ L) (x : Sq q) :
    bucket q L m x ≤ (L:ℝ)^m * profile r B q := by
  let _ : Fact q.Prime := ⟨h.1.1⟩
  have tp := pos h
  have lp : 0 < L := tp.trans_le hi
  unfold profile
  split
  next sm =>
    have low := p.sm q (shortMem.mpr ⟨h,sm⟩) inferInstance x
    have b : (2:ℝ)*m*ord q ≤ L := by
      exact_mod_cast (Nat.mul_le_mul_left (2*m) sm).trans len
    have t := cropped (by positivity : (0:ℝ)<L) (Nat.cast_nonneg _) b
    exact (grid h L m x).trans ((mul_le_mul t low ((prob h).walk m |>.pos x) (by positivity)).trans_eq
      (by ring))
  next big =>
    refine bucket_extra p.rm ?_ x
    intro y
    have le := p.big _ h (lt_of_not_ge big) inferInstance y
    have d : (L:ℝ)+ord q ≤ 2*L := by linarith [Nat.cast_le (α:=ℝ) |>.mpr hi]
    refine (grid h L r y).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) d r)
      le (((prob h).walk r).pos _) (by positivity)).trans_eq ?_)
    rw [mul_pow]
    ring

def live (q n : ℕ) := (n:Sq q) ∈ powers q
def debit (q n : ℕ) := flag (live q n)/(ord q:ℝ)

lemma live_of (h : exceptional q) (rel : relevant (length n) n q) : live q n := by
  obtain ⟨i,hi⟩ := rel
  have eq : 2^(1+i) ≡ n [MOD q^2] := (mem_filter.mp hi).2
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat] at eq
  exact (mem_powers h).mpr ⟨_,eq⟩

lemma debit_nn (q n : ℕ) : 0 ≤ debit q n := div_nonneg (nn _) (by positivity)
lemma debit_hi (q n : ℕ) : debit q n ≤ 1/(ord q:ℝ) :=
  div_le_div_of_nonneg_right (flag_le_one _) (by positivity)

lemma sum_live (q : ℕ) {w : List ℕ} (legal : value w ≤ n) :
    flag (live q (n-value w)) ≤
      ∑ x ∈ powers q, flag ((value w:Sq q) = n - x) := by
  by_cases l : live q (n-value w)
  · apply le_trans _ (single_le_sum (f:=fun x => flag ((value w:Sq q) = n-x))
      (fun _ _ => nn _) (show ((n-value w:ℕ):Sq q) ∈ powers q from l))
    rw [Nat.cast_sub legal,sub_sub_cancel,yes l,yes rfl]
  rw [no l]
  exact sum_nonneg fun _ _ => nn _

theorem active_cost (p : Plan r m B) (len : 2*m*B ≤ L)
    (h : exceptional q) (hi : ord q ≤ L) (legal : ∀ w ∈ box L m, value w ≤ n) :
    ∑ w ∈ box L m, debit q (n-value w) ≤ (L:ℝ)^m * profile r B q := by
  have tp : (0:ℝ) < ord q := by exact_mod_cast pos h
  unfold debit
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ tp]
  apply le_trans (sum_le_sum (fun w hw => sum_live q (legal w hw)))
  rw [sum_comm]
  apply (sum_le_sum (fun x _ => bound_bucket p len h hi ((n:Sq q)-x))).trans
  rw [sum_scale,size,card_powers h,mul_comm]

end
end Spread.Binary
