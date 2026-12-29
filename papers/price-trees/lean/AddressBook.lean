import PressureLimit

/-! Translate ancestor sums from arbitrary numerical slot labels to
word depths. No relationship between the numerical labels of
incomparable slots is required. -/
namespace Ties.Link
open Finset
noncomputable section
variable {k : ℕ} {W : Fin k → Word} {i j v : Fin k} {a b : ℕ}

structure Addresses (W : Fin k → Word) : Prop where
  inj : Function.Injective W
  full : ∀ i w, w <+: W i → ∃ j, W j = w
  order : ∀ i j, earlier (W i) (W j) → i < j

theorem Addresses.le (H : Addresses W) (x : W i <+: W v) (y : W j <+: W v) :
    i.val ≤ j.val ↔ (W i).length ≤ (W j).length := by
  constructor
  · intro h
    by_contra! d
    exact h.not_gt (H.order j i ⟨depth_order y x d.le,d⟩)
  intro h
  rcases h.eq_or_lt with e|e
  · exact (H.inj ((depth_order x y h).eq_of_length e)) ▸ le_rfl
  exact (H.order i j ⟨depth_order x y h,e⟩).le

lemma Addresses.segment (H : Addresses W)
    (t : Finset (Fin k)) (h : ∀ j, j ∈ t ↔ earlier (W j) (W v) ∧ a ≤ j.val)
    (d : ∀ j, earlier (W j) (W v) → (a ≤ j.val ↔ b ≤ (W j).length)) :
    t.image W = sectionAt (W v) b (W v).length := by
  ext u
  rw [mem_image,mem_section le_rfl]
  constructor
  · rintro ⟨j,m,rfl⟩
    obtain ⟨x,y⟩ := (h j).mp m
    exact ⟨x,(d j x).mp y⟩
  rintro ⟨x,y⟩
  obtain ⟨j,rfl⟩ := H.full v u x.1
  exact ⟨j,(h j).mpr ⟨x,(d j x).mpr y⟩,rfl⟩

theorem Addresses.sum (H : Addresses W) (C : State) (t : Finset (Fin k))
    (h : ∀ j, j ∈ t ↔ earlier (W j) (W v) ∧ a ≤ j.val)
    (d : ∀ j, earlier (W j) (W v) → (a ≤ j.val ↔ b ≤ (W j).length)) :
    (∑ j ∈ t, -(C (W j)).1) = -(part C (W v) b (W v).length).1 := by
  rw [part_sum le_rfl,←H.segment t h d,sum_image H.inj.injOn,Prod.fst_sum,sum_neg_distrib]

theorem Addresses.offset (H : Addresses W) (x : earlier (W i) (W v))
    (y : earlier (W j) (W v)) {c : ℕ} (e : c ≤ 1) :
    i.val+c ≤ j.val ↔ (W i).length+c ≤ (W j).length := by
  have u := H.le x.1 y.1
  have z := H.le y.1 x.1
  omega

#print axioms Ties.Link.Addresses.sum
#print axioms Ties.Link.Addresses.offset
end
end Ties.Link
