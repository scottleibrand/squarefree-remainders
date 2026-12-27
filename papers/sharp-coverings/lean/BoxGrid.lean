import BoxInvoice

namespace Protected
open Finset Real
noncomputable section

/-- Pass from actual ordered pairs of distinct-modulus rows, including
the diagonal, to the full product of nonnegative local charges. -/
lemma raw_grid {q : ℕ} (hq : q.Prime) {A : ℕ → Axis}
    (valid : ∀ p ∈ insert q (past q), Legal (A p) p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (F : Finset ℕ)
    (lay : ∀ d ∈ F, Layer q d) :
    4 * (∑ d ∈ F, ∑ e ∈ F, ∏ p ∈ insert q (past q), entry A b s q p (row q (d,e) p)) ≤
       stage b s q := by
  obtain ⟨n,sub⟩ := F.exists_nat_subset_range
  have grid := tensor (insert q (past q)) (F ×ˢ F) (range n ×ˢ range n)
    (row q) (entry A b s q) (fun _ _ _ _ => entry_nn ..)
  have hit (x : ℕ × ℕ) (h : x ∈ F ×ˢ F) (p : ℕ) (_ : p ∈ insert q (past q)) :
      row q x p ∈ range n ×ˢ range n := by
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_range.mpr (slot_bound q p (lay _ a) (mem_range.mp (sub a))),
      mem_range.mpr (slot_bound q p (lay _ b) (mem_range.mp (sub b)))⟩
  have inj (x : ℕ × ℕ) (hx : x ∈ F ×ˢ F) (y : ℕ × ℕ) (hy : y ∈ F ×ˢ F)
      (eq : ∀ p ∈ insert q (past q), row q x p = row q y p) : x = y := by
    obtain ⟨a,c⟩ := mem_product.mp hx
    obtain ⟨d,e⟩ := mem_product.mp hy
    exact Prod.ext
      (slot_eq (lay _ a) (lay _ d) (fun p hp => congrArg Prod.fst (eq p hp)))
      (slot_eq (lay _ c) (lay _ e) (fun p hp => congrArg Prod.snd (eq p hp)))
  have g := grid hit inj
  rw [sum_product] at g
  exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 4)).trans (entries hq valid hb hs hs' n)

theorem grid {q : ℕ} (hq : q.Prime) {A : ℕ → Axis}
    (valid : ∀ p ∈ insert q (past q), Legal (A p) p)
    {b K X : ℝ} (hb : Budget b) (hk : 0 < K) (F : Finset ℕ)
    (lay : ∀ d ∈ F, Layer q d)
    (large : ∀ d ∈ F, X + charge A b (insert q (past q)) ≤ log d) :
    4 * (∑ d ∈ F, ∑ e ∈ F, risk A q d e) ≤ quota b K X q := by
  obtain ⟨sp,su⟩ := scale_ok hk q
  have raw := raw_grid hq valid hb sp su F lay
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun d hd =>
    sum_le_sum (fun e he => subsidize A sp (lay d hd) (lay e he)
      (large d hd) (large e he)))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  simp_rw [←mul_sum]
  rw [mul_left_comm,quota]
  exact mul_le_mul_of_nonneg_left raw (exp_pos _).le

#print axioms grid
end
end Protected
