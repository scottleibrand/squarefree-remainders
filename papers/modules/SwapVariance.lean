import SwapEdges

/-! The same exchanges measure fluctuations of the number selected in
one class A. No distributional or independence assumption is needed. -/
namespace SwapCounts
open Finset
noncomputable section
variable {U A B s : Finset ℕ} {a b k l : ℕ}

def dev (U A : Finset ℕ) (k : ℕ) (s : Finset ℕ) : ℝ :=
  (U.card:ℝ)*(A ∩ s).card - k*A.card

lemma available (hk : k+l = U.card) (hs : s ∈ powersetCard k U) : (U \ s).card = l := by
  obtain ⟨sub,len⟩ := mem_powersetCard.mp hs
  rw [card_sdiff_of_subset sub,len,← hk,Nat.add_sub_cancel_left]

lemma hit (A : Finset ℕ) (hs : s ∈ powersetCard k U) : (A ∩ s).card ≤ k :=
  (card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp hs).2

lemma free (hk : k+l = U.card) (sub : A ⊆ U) (hs : s ∈ powersetCard k U) :
    (A \ s).card ≤ l := by
  rw [← available hk hs]
  exact card_le_card (sdiff_subset_sdiff sub Subset.rfl)

lemma off_diagonal (hk : k+l = U.card) (hs : s ∈ powersetCard k U) :
    degree A U s - degree U A s = dev U A k s := by
  have h : ((A \ s).card:ℝ)+(A ∩ s).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A s
  obtain ⟨sub,len⟩ := mem_powersetCard.mp hs
  rw [degree,degree,available hk hs,inter_eq_right.mpr sub,len,dev,← hk,Nat.cast_add,← h]
  ring

lemma degree_max (hk : k+l = U.card) (hs : s ∈ powersetCard k U) :
    degree A U s ≤ (k:ℝ)*l := by
  rw [degree,available hk hs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit A hs) (by positivity)

lemma drops (a b : ℕ) :
    dev U A k s - dev U A k (change s a b) ≤ U.card := by
  have sub : A ∩ s ⊆ insert a (A ∩ change s a b) := by
    intro x hx
    obtain ⟨ha,hs⟩ := mem_inter.mp hx
    by_cases h : x = a
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨ha,mem_insert_of_mem
      (mem_erase.mpr ⟨h,hs⟩)⟩))
  have le : ((A ∩ s).card:ℝ) ≤ (A ∩ change s a b).card + 1 := by
    exact_mod_cast (card_le_card sub).trans (card_insert_le ..)
  unfold dev
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) U.card)]

theorem variance_from {d : ℕ} (hk : k+l = U.card) (sub : A ⊆ U)
    (bound_degree : ∀ s ∈ powersetCard k U, degree A U s ≤ (d:ℝ)*l) :
    ∑ s ∈ powersetCard k U, (dev U A k s)^2 ≤
      ((powersetCard k U).card:ℝ) * (d*l*U.card:ℝ) := by
  let F := powersetCard k U
  let z := dev U A k
  let E := edges F A U
  have eq : ∑ s ∈ F, (z s)^2 = ∑ x ∈ E, (z x.1 - z (rev x).1) := by
    rw [sum_sub_distrib]
    unfold E
    rw [flip (all_send k A Subset.rfl) (all_send k U sub),edge_weight,edge_weight,← sum_sub_distrib]
    exact sum_congr rfl fun s hs => by rw [← sub_mul,off_diagonal hk hs];exact sq _
  have bound : ∑ x ∈ E, (z x.1 - z (rev x).1) ≤ ∑ _ ∈ E, (U.card:ℝ) :=
    sum_le_sum fun x _ => drops x.2.1 x.2.2
  have ct : (E.card:ℝ) ≤ (F.card:ℝ)*((d:ℝ)*l) := by
    rw [show E=edges F A U from rfl,edge_size]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=F) bound_degree)
  rw [sum_const,nsmul_eq_mul] at bound
  exact eq.le.trans (bound.trans ((mul_le_mul_of_nonneg_right ct (Nat.cast_nonneg _)).trans_eq
    (mul_assoc ..)))

theorem variance (hk : k+l = U.card) (sub : A ⊆ U) :
    ∑ s ∈ powersetCard k U, (dev U A k s)^2 ≤
      ((powersetCard k U).card:ℝ) * (k*l*U.card:ℝ) :=
  variance_from hk sub (fun _ hs => degree_max hk hs)

theorem small_variance (hk : k+l = U.card) (sub : A ⊆ U) :
    ∑ s ∈ powersetCard k U, (dev U A k s)^2 ≤
      ((powersetCard k U).card:ℝ) * (A.card*l*U.card:ℝ) := by
  apply variance_from hk sub
  intro s hs
  rw [degree,available hk hs]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (inter_subset_left (s₁:=A) (s₂:=s))) (by positivity)

theorem mean_dev {δ : ℝ} (dp : 0 < δ) (hk : k+l = U.card) (sub : A ⊆ U)
    (size : (U.card:ℝ) ≤ δ^2 * (k*l:ℝ)) :
    ∑ s ∈ powersetCard k U, |dev U A k s| ≤
      ((powersetCard k U).card:ℝ) * (δ*(k*l:ℝ)) := by
  let F := powersetCard k U
  have h := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun s => |dev U A k s|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at h
  have v := variance hk sub
  have w : (∑ s ∈ F, |dev U A k s|)^2 ≤ ((F.card:ℝ) * (δ*(k*l:ℝ)))^2 := by
    refine h.trans ((mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans ?_)
    calc
      _ ≤ (F.card:ℝ) * (F.card * (k*l*(δ^2*(k*l:ℝ)))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left size (by positivity)) (by positivity)) (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp w

#print axioms variance
#print axioms mean_dev
end
end SwapCounts
