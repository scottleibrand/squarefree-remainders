import ScreenConclusion

/-! A uniform absolute estimate for a finite modular test on any initial segment of positions. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

def count (B x : ℕ) (F : Finset (Finset ℕ)) := size (F.filter (test B x))

lemma restrict (L r B x : ℕ) :
    0 ≤ total L r (safe B x) - r.factorial * count B x (layer L r) ∧
    total L r (safe B x) - r.factorial * count B x (layer L r) ≤
      (L:ℝ)^r - (L.descFactorial r:ℝ) := by
  let f (w : List ℕ) := flag (safe B x w)
  have u : (∑ w ∈ PlusRow.perms r (slots L), f w) = r.factorial*count B x (layer L r) := by
    rw [PlusRow.perms,sum_biUnion (PlusRow.apart ..),count,← flag_sum,mul_sum]
    apply sum_congr rfl
    intro t ht
    have a : (∑ w ∈ JointCounts.orders t, f w) =
        ∑ _ ∈ JointCounts.orders t, flag (test B x t) := by
      apply sum_congr rfl
      intro w hw
      have nd := (JointCounts.order_mem.mp hw).nodup_iff.mpr (nodup_toList _)
      have eq : shift w = value t := by
        rw [← JointCounts.forget hw,value,List.sum_toFinset _ nd]
        rfl
      unfold f safe
      rw [eq]
      rfl
    rw [a,sum_const,nsmul_eq_mul,PlusRow.order_size,(mem_powersetCard.mp ht).2]
  rw [← u,total]
  have p := PlusRow.contained (Subset.refl (slots L)) r
  refine ⟨sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => nn _)),?_⟩
  have c := sum_le_sum_of_subset_of_nonneg (f:=fun w => 1-f w) p
    (fun _ _ _ => sub_nonneg.mpr (flag_le_one _))
  rw [sum_sub_distrib,sum_sub_distrib,sum_size,sum_size,tuples_size,size,PlusRow.perms_size,
    slots_card] at c
  unfold f at *
  linarith only [c]

def deviation (B T r x : ℕ) (F : Finset (Finset ℕ)) :=
  count B x F - model B T r x * size F

lemma basic (cy : cycle B T) (samp : Terminal.sampling B T h r δ)
    (le : L ≤ h) (x : ℕ) :
    (r.factorial:ℝ)*|deviation B T r x (layer L r)| ≤ 2*δ*(h:ℝ)^r := by
  obtain ⟨u,v⟩ := samp L le x
  obtain ⟨lo,hi⟩ := restrict L r B x
  obtain ⟨a,b⟩ := model_range cy.1 B r x
  have p := mul_nonneg a (lo.trans hi)
  have q := (mul_le_of_le_one_left (lo.trans hi) b).trans v
  rw [mul_sub] at p q
  rw [abs_le] at u
  rw [← abs_of_pos (show 0 < (r.factorial:ℝ) by positivity),← abs_mul,deviation,mul_sub,
    mul_left_comm _ (model B T r x),size,layer_card,
    ← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,abs_le]
  constructor <;> linarith only [u,lo,hi,v,p,q]

lemma compare {F G : Finset (Finset ℕ)} (cy : cycle B T) (sub : F ⊆ G) (r x : ℕ) :
    |deviation B T r x F| ≤ |deviation B T r x G| + (size G-size F) := by
  have dn := sub_nonneg.mpr (size_mono sub)
  have a : count B x F ≤ count B x G := size_mono (filter_subset_filter _ sub)
  have b : size F - count B x F ≤ size G - count B x G := by
    have p := sum_le_sum_of_subset_of_nonneg (f:=fun s => 1-flag (test B x s)) sub
      (fun _ _ _ => sub_nonneg.mpr (flag_le_one _))
    rw [sum_sub_distrib,sum_sub_distrib,sum_size,sum_size,flag_sum,flag_sum] at p
    exact p
  obtain ⟨l,u⟩ := model_range cy.1 B r x
  have p := mul_nonneg l dn
  have q := mul_le_of_le_one_left dn u
  rw [mul_sub] at p q
  unfold deviation
  have v := le_abs_self (count B x G - model B T r x*size G)
  have w := neg_le_abs (count B x G - model B T r x*size G)
  rw [abs_le]
  constructor <;> linarith only [a,b,p,q,v,w]

#print axioms basic
#print axioms compare
end
end EdgeLaw
