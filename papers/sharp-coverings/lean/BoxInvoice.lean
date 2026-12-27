import BoxRows
import BoxTail

namespace Protected
open Finset Real
noncomputable section

def charge (A : ℕ → Axis) (b : ℝ) (P : Finset ℕ) :=
  ∑ p ∈ P, price b p * (A p).cost

def weight (A : ℕ → Axis) (b s : ℝ) (q d : ℕ) :=
  ∏ p ∈ insert q (past q), factor s p (d.factorization p) * offset b s p (A p)

def joint (A : ℕ → Axis) (P : Finset ℕ) (d e : ℕ) :=
  ∏ p ∈ P, prior p (A p) (d.factorization p) (e.factorization p)

def w (A : ℕ → Axis) (q d : ℕ) := mass q (A q) (d.factorization q)

def risk (A : ℕ → Axis) (q d e : ℕ) :=
  w A q d * w A q e * joint A (past q) d e

lemma joint_nn (A : ℕ → Axis) (P : Finset ℕ) (d e : ℕ) :
    0 ≤ joint A P d e := prod_nonneg (fun _ _ => prior_pos ..)

lemma w_nn (A : ℕ → Axis) (q d : ℕ) : 0 ≤ w A q d := mass_pos ..

lemma risk_nn (A : ℕ → Axis) (q d e : ℕ) : 0 ≤ risk A q d e :=
  mul_nonneg (mul_nonneg (w_nn ..) (w_nn ..)) (joint_nn ..)

lemma charge_mono (A : ℕ → Axis) {b : ℝ} (hb : Budget b) {P R : Finset ℕ}
    (sub : P ⊆ R) : charge A b P ≤ charge A b R :=
  sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => mul_nonneg (hb.cost_pos p).le (Nat.cast_nonneg _))

theorem weight_eq (A : ℕ → Axis) (b s : ℝ) {q d : ℕ} (hd : Layer q d) :
    weight A b s q d = exp (s * (log d - charge A b (insert q (past q)))) := by
  have lg : ∑ p ∈ insert q (past q), (d.factorization p:ℝ) * log p = log d := by
    refine le_antisymm (le_of_eq ?_) (ge_of_eq ?_) <;>
      rw [← log_sum d hd.nz] <;> symm <;>
      refine sum_subset hd.2 (fun p _ hp => ?_) <;>
      simp [d.factorization.notMem_support_iff.mp hp]
  simp only [weight,factor,offset,←exp_nat_mul,←exp_add,←exp_sum]
  congr 1
  rw [←lg,charge,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma entries_eq (A : ℕ → Axis) (b s : ℝ) {q d e : ℕ} (hd : Layer q d) (he : Layer q e) :
    (∏ p ∈ insert q (past q), entry A b s q p (row q (d,e) p)) =
      weight A b s q d * weight A b s q e * risk A q d e := by
  have no : q ∉ past q := by simp
  have eq (p : ℕ) (hp : p ∈ past q) :
      entry A b s q p (row q (d,e) p) =
       (factor s p (d.factorization p) * offset b s p (A p)) *
       (factor s p (e.factorization p) * offset b s p (A p)) *
       prior p (A p) (d.factorization p) (e.factorization p) := by
    have ne := (in_past.mp hp).1.ne
    simp only [entry,row,slot,pair,ite_eq_right ne]
    ring
  unfold weight risk joint w
  rw [prod_insert no,prod_insert no,prod_insert no,prod_congr rfl eq]
  simp only [prod_mul_distrib,entry,row,slot,↓reduceIte,
    Nat.sub_add_cancel hd.positive,Nat.sub_add_cancel he.positive,single]
  ring

lemma subsidize (A : ℕ → Axis) {b s X : ℝ} (hs : 0 < s)
    {q d e : ℕ} (hd : Layer q d) (he : Layer q e)
    (dx : X + charge A b (insert q (past q)) ≤ log d)
    (ex : X + charge A b (insert q (past q)) ≤ log e) :
    risk A q d e ≤ exp (-2*s*X) * ∏ p ∈ insert q (past q), entry A b s q p (row q (d,e) p) := by
  rw [entries_eq _ _ _ hd he,weight_eq _ _ _ hd,weight_eq _ _ _ he,
    ← mul_assoc,←exp_add,←exp_add]
  exact le_mul_of_one_le_left (risk_nn ..) (one_le_exp_iff.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left dx hs.le,mul_le_mul_of_nonneg_left ex hs.le]))

#print axioms subsidize
end
end Protected
