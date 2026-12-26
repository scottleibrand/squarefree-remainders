import SlopeLocal

/-! For one fixed set of exponents, the affordable extensions are an
initial segment of exponents, except for those already present.
An entire short segment and the exceptions on a long segment each
cost at most δh. We never have to charge both costs on the same row. -/
namespace Slope.SmallRows
open Finset BinaryLayer Spread
open scoped Classical
noncomputable section
variable {R : ℕ → Prop}
variable {h l K n i W : ℕ} {a δ : ℝ} {s : Finset ℕ}

def extensions (F : Finset (Finset ℕ)) (s : Finset ℕ) :=
  F.filter fun t => s ⊆ t

def initial (s : Finset ℕ) (h n W : ℕ) :=
  ∀ i : ℕ, 0 < i → (i ≤ W ↔ i ≤ h ∧ value s + 2^i < n)

lemma cutoff (s : Finset ℕ) (h n : ℕ) : ∃ W ≤ h, initial s h n W := by
  let T := (slots h).filter fun i => value s + 2^i < n
  by_cases m : T.Nonempty
  · obtain ⟨w,lt⟩ := mem_filter.mp (max'_mem T m)
    have wh := (slots_mem.mp w).2
    refine ⟨T.max' m,wh,fun i ip => ⟨fun iw => ⟨iw.trans wh,?_⟩,?_⟩⟩
    · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) iw) _) lt
    exact fun ⟨ih,il⟩ => le_max' T _ (mem_filter.mpr ⟨slots_mem.mpr ⟨ip,ih⟩,il⟩)
  refine ⟨0,Nat.zero_le _,fun i ip => ⟨fun z => False.elim ((not_le.mpr ip) z),?_⟩⟩
  exact fun ⟨ih,il⟩ => False.elim (m ⟨i,mem_filter.mpr ⟨slots_mem.mpr ⟨ip,ih⟩,il⟩⟩)

lemma add_power (out : i ∉ s) : value (insert i s) = value s + 2^i := by
  unfold value
  rw [sum_insert out,add_comm]

lemma all_bound (hs : s ∈ layer h l) (cut : initial s h n W) :
    size (extensions (viable h (l+1) n) s) ≤ W := by
  have sub : extensions (viable h (l+1) n) s ⊆
      (Ioc 0 W).image (fun i => insert i s) := by
    intro t ht
    obtain ⟨v,st⟩ := mem_filter.mp ht
    obtain ⟨u,lt⟩ := mem_filter.mp v
    obtain ⟨incl,len⟩ := layer_mem.mp u
    obtain ⟨i,out,rfl⟩ := exists_eq_insert_iff.mpr
      ⟨st,by rw [(layer_mem.mp hs).2,len]⟩
    obtain ⟨ip,ih⟩ := slots_mem.mp (incl (mem_insert_self i s))
    rw [add_power out] at lt
    exact mem_image.mpr ⟨i,mem_Ioc.mpr ⟨ip,(cut i ip).mpr ⟨ih,lt⟩⟩,rfl⟩
  have count := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ioc,Nat.sub_zero] at count
  exact Nat.cast_le.mpr count

lemma good_bound (hs : s ∈ layer h l) (cut : initial s h n W) :
    size (kept R (plus s W) n) ≤ size (extensions (marked R h (l+1) n) s) + (l:ℝ) := by
  let A := (Ioc 0 W).filter fun i => R (n-(value s + 2^i))
  have sub : kept R (plus s W) n ⊆ A.image (fun i => value s + 2^i) := by
    intro x hx
    obtain ⟨v,sq⟩ := mem_filter.mp hx
    obtain ⟨i,ii,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨ii,sq⟩,rfl⟩
  have inc : (A \ s).card ≤ (extensions (marked R h (l+1) n) s).card := by
    apply card_le_card_of_injOn (fun i => insert i s)
    · intro i hi
      obtain ⟨ia,out⟩ := mem_sdiff.mp hi
      obtain ⟨ii,sq⟩ := mem_filter.mp ia
      obtain ⟨ip,iw⟩ := mem_Ioc.mp ii
      obtain ⟨ih,lt⟩ := (cut i ip).mp iw
      have mem : insert i s ∈ layer h (l+1) := layer_mem.mpr
        ⟨insert_subset (slots_mem.mpr ⟨ip,ih⟩) (layer_mem.mp hs).1,
          by rw [card_insert_of_notMem out,(layer_mem.mp hs).2]⟩
      rw [← add_power out] at lt sq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem,lt⟩,sq⟩,subset_insert _ _⟩
    intro i hi j _ eq
    change insert i s = insert j s at eq
    have e : i ∈ insert j s := eq ▸ mem_insert_self i s
    exact (mem_insert.mp e).resolve_right (mem_sdiff.mp hi).2
  have loss : A.card ≤ (A \ s).card + l := by
    rw [← (layer_mem.mp hs).2]
    refine (card_le_card ?_).trans (card_union_le (A \ s) s)
    intro i hi
    by_cases t : i ∈ s
    · exact mem_union_right _ t
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,t⟩)
  have count := (card_le_card sub).trans card_image_le
  unfold size
  exact_mod_cast count.trans (loss.trans (Nat.add_le_add_right inc l))

lemma row (ap : 0 < a) (al : a ≤ 1) (lk : l ≤ K) (dk : (K:ℝ) ≤ δ*h)
    (odd : Odd n) (ok : prepared R a δ h K n) (hs : s ∈ layer h l) :
    a * size (extensions (viable h (l+1) n) s) ≤
      size (extensions (marked R h (l+1) n) s) + δ*h := by
  obtain ⟨W,wh,cut⟩ := cutoff s h n
  refine (mul_le_mul_of_nonneg_left (all_bound hs cut) ap.le).trans ?_
  rcases lt_or_ge (W:ℝ) (δ*h) with short|long
  · exact (mul_le_of_le_one_left (Nat.cast_nonneg W) al).trans
      (short.le.trans (le_add_of_nonneg_left (size_nonneg _)))
  have v : ∀ x ∈ plus s W, x < n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ip,iw⟩ := mem_Ioc.mp hi
    exact ((cut i ip).mp iw).2
  have count : a * W ≤ size (kept R (plus s W) n) :=
    le_of_not_gt fun few => ok.1 l lk s hs W wh long ⟨odd,v,few⟩
  exact count.trans ((good_bound hs cut).trans
    (add_le_add_right ((Nat.cast_le.mpr lk).trans dk) _))

end
end Slope.SmallRows
