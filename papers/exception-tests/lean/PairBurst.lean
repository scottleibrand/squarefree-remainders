import PairCluster
import ExceptionBound

/-! Outside a small exceptional set, only constantly many offsets
in [0,R] meet a prime square larger than R^(12k). -/
namespace PairBound
open Finset ShiftGap
open scoped Classical
noncomputable section

def marked (k R n : ℕ) : Finset ℕ :=
  (Icc 0 R).filter (fun a => ∃ q, q.Prime ∧ R^(6*k) < q ∧ a ≡ n [MOD q^2])

def veryLarge (k R n : ℕ) : Prop :=
  ∃ a ≤ R, a < n ∧ ∃ q > R^(12*k), q^2 ∣ n-a

variable {R k j n : ℕ} {S : Finset ℕ}

lemma any_offset (rp : 0 < R) (blk : ∀ n ∈ S, Block k R n)
    (obs : ∀ n ∈ S, veryLarge k R n) :
    S.card ≤ (R+1)*R^(18*k) := by
  let F := fun a => S.filter (fun n => a < n ∧ ∃ q > R^(12*k), q^2 ∣ n-a)
  have cover (n : ℕ) (hn : n ∈ S) : ∃ a ∈ Icc 0 R, n ∈ F a := by
    obtain ⟨a,ar,hit⟩ := obs n hn
    exact ⟨a,mem_Icc.mpr ⟨Nat.zero_le _,ar⟩,mem_filter.mpr ⟨hn,hit⟩⟩
  have per (a : ℕ) : ((F a).card:ℝ) ≤ (R:ℝ)^(18*k) := by
    apply (largeOne (t:=a) (X:=R^(30*k)) (B:=R^(12*k)) (by positivity)
      (fun n h => ⟨(blk n (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)).trans
    push_cast
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add,
      show 18*k+12*k=30*k by omega]
  have cnt := (coverCard F cover).trans (sum_le_sum (s:=Icc 0 R) (fun a _ => per a))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.sub_zero] at cnt
  exact_mod_cast cnt

lemma few_marked (rp : 2 ≤ R) (kp : 2 ≤ k) (blk : Block k R n)
    (no : ¬veryLarge k R n) (clean : ¬cluster k R n) :
    (marked k R n).card ≤ 6*k := by
  apply sparse_offsets rp clean _ (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  intro a ha
  obtain ⟨ar,q,prime,low,hit⟩ := mem_filter.mp ha
  have ar' := (mem_Icc.mp ar).2
  have an := (floor_block rp kp blk ar').1
  refine ⟨q,prime,low,?_,hit⟩
  by_contra! large
  exact no ⟨a,ar',an,q,large,(Nat.modEq_iff_dvd' an.le).mp hit⟩

theorem burst_count (s : Strong k j R) (kp : 2 ≤ k) (blk : ∀ n ∈ S, Block k R n)
    (many : ∀ n ∈ S, 6*k < (marked k R n).card) :
    S.card ≤ R^(18*k+23) := by
  have u := s.large
  have rp : 2 ≤ R := by omega
  let D := S.filter (veryLarge k R)
  let E := S.filter (fun n => ¬veryLarge k R n)
  have d : D.card ≤ (R+1)*R^(18*k) := any_offset (by omega)
    (fun n h => blk n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have e : E.card ≤ R^(18*k+22) := by
    apply cluster_count s kp (fun n h => blk n (mem_filter.mp h).1)
    intro n hn
    obtain ⟨mem,no⟩ := mem_filter.mp hn
    exact of_not_not (fun c => (many n mem).not_ge (few_marked rp kp (blk n mem) no c))
  have hi : R+1 ≤ R^22 := le_trans (by nlinarith : R+1 ≤ R^2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have d' : D.card ≤ R^(18*k+22) := by
    apply d.trans
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ hi
  rw [← card_filter_add_card_filter_not (s:=S) (veryLarge k R)]
  apply (Nat.add_le_add d' e).trans
  rw [← two_mul,pow_succ' R (18*k+22)]
  exact Nat.mul_le_mul_right _ rp

end
end PairBound
