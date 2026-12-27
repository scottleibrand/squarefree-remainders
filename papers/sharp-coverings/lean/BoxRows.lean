import BoxPeak
import BoxTensor

namespace Protected
open Finset Real
noncomputable section

def Layer (q d : ℕ) : Prop :=
  q ∈ d.primeFactors ∧ d.primeFactors ⊆ insert q (past q)

lemma Layer.nz {q d : ℕ} (h : Layer q d) : d ≠ 0 :=
  (Nat.mem_primeFactors.mp h.1).2.2

lemma Layer.positive {q d : ℕ} (h : Layer q d) : 0 < d.factorization q :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show q ∈ d.factorization.support from h.1))

def slot (q d p : ℕ) : ℕ :=
  if p = q then d.factorization p - 1 else d.factorization p

def row (q : ℕ) (de : ℕ × ℕ) (p : ℕ) := (slot q de.1 p,slot q de.2 p)

lemma slot_bound (q p : ℕ) {d n : ℕ} (hd : Layer q d) (hn : d < n) :
    slot q d p < n := by
  have := (Nat.factorization_lt p hd.nz).trans hn
  unfold slot
  split <;> omega

lemma slot_eq {q d e : ℕ} (hd : Layer q d) (he : Layer q e)
    (h : ∀ p ∈ insert q (past q), slot q d p = slot q e p) : d = e := by
  apply Nat.factorization_inj hd.nz he.nz
  ext p
  by_cases hp : p ∈ insert q (past q)
  · have a := h p hp
    unfold slot at a
    split at a
    next eq =>
      subst p
      have := hd.positive
      have := he.positive
      omega
    exact a
  have xd := mt (@hd.2 p) hp
  have xe := mt (@he.2 p) hp
  exact (d.factorization.notMem_support_iff.mp xd).trans
    (e.factorization.notMem_support_iff.mp xe).symm

def entry (A : ℕ → Axis) (b s : ℝ) (q p : ℕ) (ij : ℕ × ℕ) :=
  if p = q then
    single b s p (A p) (ij.1+1) * single b s p (A p) (ij.2+1)
  else pair b s p (A p) ij.1 ij.2

lemma entry_nn (A : ℕ → Axis) (b s : ℝ) (q p : ℕ) (ij : ℕ × ℕ) :
    0 ≤ entry A b s q p ij := by
  unfold entry
  split
  · exact mul_nonneg (single_pos ..) (single_pos ..)
  exact pair_pos ..

lemma prior_limit {p : ℕ} {A : Axis} (hp : p.Prime) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, pair b s p A i j) ≤ localLimit b s p := by
  unfold localLimit
  split
  next h =>
    subst p
    exact binary_total ha hb hs hs' n
  next h =>
    exact odd_total (by have := hp.two_le; omega) ha hb hs (by linarith) n

lemma current_limit {p : ℕ} {A : Axis} (hp : p.Prime) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, single b s p A (i+1)) ≤ startLimit b s p := by
  unfold startLimit
  split
  next h =>
    subst p
    exact binary_new ha hb hs hs' n
  next h =>
    exact new_total (by have := hp.two_le; omega) ha hb hs (by linarith) n

theorem entries {q : ℕ} (hq : q.Prime) {A : ℕ → Axis}
    (valid : ∀ p ∈ insert q (past q), Legal (A p) p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (n : ℕ) :
    4 * (∏ p ∈ insert q (past q), ∑ ij ∈ range n ×ˢ range n, entry A b s q p ij) ≤
      stage b s q := by
  have no : q ∉ past q := by simp
  rw [prod_insert no,stage,←mul_assoc]
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [sum_product]
    simp only [entry,↓reduceIte, ←mul_sum, ←sum_mul, ←sq]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => single_pos ..))
      (current_limit hq (valid q (mem_insert_self ..)) hb hs hs' n) 2
  · apply prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => entry_nn ..))
    intro p hp
    obtain ⟨l,pr⟩ := in_past.mp hp
    rw [sum_product]
    simp only [entry,ite_eq_right l.ne]
    exact prior_limit pr (valid p (mem_insert_of_mem hp)) hb hs hs' n
  · exact prod_nonneg fun _ _ => sum_nonneg (fun _ _ => entry_nn ..)
  · positivity

#print axioms entries
end
end Protected
