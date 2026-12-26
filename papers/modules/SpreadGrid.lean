import SpreadBox

/-! Compare a finite block of exponents with one complete orbit.
Only the first r blocks are needed for primes of large order. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders
open scoped Classical
noncomputable section
variable {q L j m : ℕ}

def key (q L j i : ℕ) := (2:Sq q)^(bit L j i)

def bucket (q L j : ℕ) (z : Sq q) :=
  ∑ w ∈ box L j, flag ((value w:Sq q) = z)

lemma bucket_step (q L j : ℕ) (z : Sq q) :
    bucket q L (j+1) z = ∑ i ∈ range L, bucket q L j (z - key q L j i) := by
  rw [bucket,box_sum]
  apply sum_congr rfl
  intro i _
  unfold bucket
  apply sum_congr rfl
  intro w _
  rw [value_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,key,eq_sub_iff_add_eq,add_comm]

lemma bucket_extra {C : ℝ} (hi : j ≤ m) (bd : ∀ z, bucket q L j z ≤ (L:ℝ)^j * C) :
    ∀ z, bucket q L m z ≤ (L:ℝ)^m * C := by
  induction m, hi using Nat.le_induction with
  | base => exact bd
  | succ k _ ih =>
    intro z
    rw [bucket_step]
    exact (sum_le_sum (fun i _ => ih (z - key q L k i))).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← pow_succ'])

lemma class_bound (h : exceptional q) (L j : ℕ) (x : Sq q) :
    size ((range L).filter (fun i => key q L j i = x)) ≤
      ((L:ℝ)+ord q)*law q x := by
  have tp : (0:ℝ) < ord q := by exact_mod_cast pos h
  by_cases mem : x ∈ powers q
  · obtain ⟨a,rfl⟩ := (mem_powers h).mp mem
    have sub : (range L).filter (fun i => key q L j i = (2:Sq q)^a) ⊆
        WeightedGap.ap (j*L+1) L (ord q) a := by
      intro i hi
      obtain ⟨l,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨l,(eq_pow h _ _).mp e⟩
    refine (size_mono sub).trans ?_
    apply (WeightedGap.apBounds (j*L+1) L (ord q) a (pos h)).2.trans
    rw [law,yes mem]
    exact le_of_eq (by field_simp)
  have empty : (range L).filter (fun i => key q L j i = x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i hi => mem ((mem_powers h).mpr ⟨_,(mem_filter.mp hi).2⟩)
  rw [empty,law,no mem]
  simp [size]

variable [Fact q.Prime]

lemma rotate (h : exceptional q) (L j : ℕ) (z : Sq q) (g : Sq q → ℝ)
    (gn : ∀ x, 0 ≤ g x) :
    ∑ i ∈ range L, g (z - key q L j i) ≤
      ((L:ℝ)+ord q) * mix (law q) g z := by
  rw [← sum_fiberwise (range L) (key q L j),mix,mul_sum]
  apply sum_le_sum
  intro x _
  rw [sum_congr rfl (g:=fun _ => g (z-x))
    (fun i hi => by rw [(mem_filter.mp hi).2]),sum_scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (class_bound h L j x) (gn _)

lemma grid (h : exceptional q) (L j : ℕ) (z : Sq q) :
    bucket q L j z ≤ ((L:ℝ)+ord q)^j * walk (law q) j z := by
  induction j generalizing z with
  | zero => simp [bucket,box,walk,atom]
  | succ j ih =>
    rw [bucket_step]
    apply le_trans (sum_le_sum (fun i _ => ih (z - key q L j i)))
    rw [← mul_sum,pow_succ ((L:ℝ)+ord q) j,mul_assoc,walk]
    exact mul_le_mul_of_nonneg_left (rotate h L j z _ ((prob h).walk j).pos)
      (by positivity)

end
end Spread.Binary
