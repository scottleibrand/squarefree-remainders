import LawBill

/-! Two ways a branch terminates. With no remaining primes, only
rounding matters. Otherwise the boundary cost pays for the observed hits. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

lemma rough (v : Valid k f P) (h : Bounded F B) :
    |error k f P b N d S F| ≤ B*(S.card + (N:ℝ)/(d:ℝ)^k) := by
  have t : |total k f P b S F| ≤ B*S.card := by
    apply (abs_sum_le_sum_abs ..).trans
    exact (sum_le_sum (s:=S) (fun i _ => h (emit k f P (b+i)))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
  unfold error
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/(d:ℝ)^k),mul_add B,mul_comm B (_/_)]
  exact add_le_add t (mul_le_mul_of_nonneg_left (ideal_le v h) (by positivity))

lemma complete (c : Funds k N T Y C α) (h : Bounded F B)
    (small : rad A ≤ Y) (dp : 0 < rad A)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f ∅ b N (rad A) S F| ≤ B*budget k f T Y C α A ∅ b S := by
  have r := c.round _ dp small
  have u := apBounds b N ((rad A)^k) z (by positivity)
  rw [Nat.cast_pow,← s] at u
  have low : |(S.card:ℝ)-N/(rad A:ℝ)^k| ≤ 1 := by rw [abs_le];constructor <;> linarith
  have w : (1:ℝ) ≤ budget k f T Y C α A ∅ b S := by
    apply le_trans _ (funding c.nn)
    linarith [spill_nn (k:=k) (f:=f) (A:=A) (P:=∅) (b:=b) (S:=S) (T:=T) (Y:=Y)]
  have e : total k f ∅ b S F = (S.card:ℝ)*F ∅ := by
    simp [total,emit]
  rw [error,e,ideal_zero,← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul (h ∅) (low.trans w) (abs_nonneg _) h.nonneg

lemma stop (c : Funds k N T Y C α) (h : Bounded F B)
    (v : Valid k f P) (large : T < rad A) (e : edge T A)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f P b N (rad A) S F| ≤ B*budget k f T Y C α A P b S := by
  apply (rough v h).trans
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  apply le_trans _ (funding c.nn)
  have t := c.tail _ large
  have q := spill_nn (k:=k) (f:=f) (A:=A) (P:=P) (b:=b) (S:=S) (T:=T) (Y:=Y)
  rcases lt_or_ge Y (rad A) with l|l
  · have a := spill_large (k:=k) (f:=f) (P:=P) (b:=b) (S:=S) (A:=A) (T:=T) (Y:=Y) ⟨l,e⟩
    linarith [show 0 ≤ (N:ℝ)/(rad A:ℝ)^k by positivity]
  have dp : 0 < rad A := by omega
  have u := (apBounds b N ((rad A)^k) z (by positivity)).2
  rw [Nat.cast_pow,← s] at u
  linarith [c.round _ dp l]

end
end PairBound.Law
