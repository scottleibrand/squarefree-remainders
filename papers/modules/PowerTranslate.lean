import PowerAverage

/-! Count bad translations before choosing an input. This avoids paying
for all possible prefixes in the exceptional-set estimate. -/
namespace PowerCounts
open Finset Spread Representation
open scoped Classical
noncomputable section
variable {H r j n X : ℕ} {P : ℕ → Prop} {A : Finset ℕ} {δ : ℝ}

def frequent (P : ℕ → Prop) (δ : ℝ) (n : ℕ) :=
  ∃ r ≤ Nat.log 2 n, δ*volume (Nat.log 2 n) r < load P (Nat.log 2 n) r n
def domain (X : ℕ) (P : ℕ → Prop) := (Ioc 0 X).filter P

lemma translate_count (sub : A ⊆ Ioc 0 X) (P : ℕ → Prop) (u : List ℕ) :
    (∑ n ∈ A, flag (shiftedBad P n u)) ≤ size (domain X P) := by
  rw [flag_sum,size,size,Nat.cast_le]
  refine card_le_card_of_injOn (fun n => n-shift u) ?_ ?_
  · intro n hn
    obtain ⟨h,lo,bad⟩ := mem_filter.mp hn
    have hx := mem_Ioc.mp (sub h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sub_pos_of_lt lo,(Nat.sub_le ..).trans hx.2⟩,bad⟩
  intro n hn m hm same
  have h := (mem_filter.mp hn).2.1
  have g := (mem_filter.mp hm).2.1
  change n-shift u = m-shift u at same
  omega

lemma load_count (sub : A ⊆ Ioc 0 X) (P : ℕ → Prop) (H r : ℕ) :
    (∑ n ∈ A, load P H r n) ≤ volume H r * size (domain X P) := by
  unfold load
  rw [sum_comm]
  exact (sum_le_sum (fun u _ => translate_count sub P u)).trans_eq
    (by rw [sum_scale,draw_size])

def heavy (P : ℕ → Prop) (δ : ℝ) (H r n : ℕ) := δ*volume H r < load P H r n

lemma heavy_count (X : ℕ) (P : ℕ → Prop) (hp : 0 < δ) (H r : ℕ) :
    size (domain X (heavy P δ H r)) ≤ size (domain X P)/δ := by
  let A := domain X (heavy P δ H r)
  by_cases nonempty : A.Nonempty
  · have pos : 0 < volume H r := by
      rw [← draw_size,size_pos]
      by_contra bad
      obtain ⟨n,hn⟩ := nonempty
      have t := (mem_filter.mp hn).2
      simp only [heavy,load,← draw_size,not_nonempty_iff_eq_empty.mp bad,size,
        card_empty,Nat.cast_zero,mul_zero,sum_empty,lt_self_iff_false] at t
    have le : ∑ _ ∈ A, δ*volume H r ≤ ∑ n ∈ A, load P H r n :=
      sum_le_sum fun _ h => le_of_lt ((mem_filter.mp h).2 : δ * _ < _)
    rw [sum_scale] at le
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc,mul_comm (size (domain X P))]
    exact le.trans (load_count (filter_subset ..) P H r)
  change size A ≤ _
  rw [not_nonempty_iff_eq_empty.mp nonempty,size,card_empty,Nat.cast_zero]
  exact div_nonneg (size_nonneg _) hp.le

theorem frequent_bound (P : ℕ → Prop) (hp : 0 < δ) (X : ℕ) :
    size (domain X (frequent P δ)) ≤
      ((Nat.log 2 X:ℝ)+1)^2 * (size (domain X P)/δ) := by
  let L := range (Nat.log 2 X + 1)
  let U := fun p : ℕ × ℕ => domain X (heavy P δ p.1 p.2)
  have sub : domain X (frequent P δ) ⊆ (L ×ˢ L).biUnion U := by
    intro n hn
    obtain ⟨ni,r,le,bad⟩ := mem_filter.mp hn
    have h := Nat.log_mono_right (b:=2) (mem_Ioc.mp ni).2
    exact mem_biUnion.mpr ⟨(Nat.log 2 n,r),mem_product.mpr
      ⟨mem_range.mpr (by simp;omega),mem_range.mpr (by simp;omega)⟩,mem_filter.mpr ⟨ni,bad⟩⟩
  have union : size ((L ×ˢ L).biUnion U) ≤ ∑ p ∈ L ×ˢ L, size (U p) := by
    unfold size
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  refine ((size_mono sub).trans union).trans ((sum_le_sum
    (fun p _ => heavy_count X P hp p.1 p.2)).trans_eq ?_)
  rw [sum_scale,size,card_product]
  simp only [L,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sq]

#print axioms frequent_bound
end
end PowerCounts
