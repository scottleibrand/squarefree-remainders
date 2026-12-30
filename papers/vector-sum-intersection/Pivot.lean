import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-! A first-shared-coordinate refinement of Chains.lean (fa9a9cbe).
The compression induction and the final volume summation follow that file. -/
namespace Pivot
open Finset
noncomputable section
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

def width (x d : H → ℕ) := #{h | 0 < x h ∨ 0 < d h}
def shared (x d : H → ℕ) : Finset H := {h | 0 < x h ∧ 0 < d h}
def overlap (x d : H → ℕ) := (shared x d).card

def fixed (x d : H → ℕ) : Finset H :=
  (shared x d).filter fun h => ∃ j ∈ shared x d, Fintype.equivFin H j < Fintype.equivFin H h

lemma count (x d : H → ℕ) : (fixed x d).card = overlap x d - 1 := by
  unfold fixed overlap
  by_cases h : (shared x d).Nonempty
  · obtain ⟨i,hi,lo⟩ := exists_min_image _ (Fintype.equivFin H) h
    have eq : ((shared x d).filter fun h => ∃ j ∈ shared x d,
        Fintype.equivFin H j < Fintype.equivFin H h) = (shared x d).erase i := by
      ext k
      rw [mem_filter,mem_erase]
      constructor
      · rintro ⟨hk,j,hj,l⟩
        exact ⟨fun e => (lo j hj).not_gt (e ▸ l),hk⟩
      · rintro ⟨ne,hk⟩
        exact ⟨hk,i,hi,lt_of_le_of_ne (lo k hk) (fun e => ne ((Fintype.equivFin H).injective e.symm))⟩
    rw [eq,card_erase_of_mem hi]
  · simp [not_nonempty_iff_eq_empty.mp h]

def palette (m : ℕ) (x d : H → ℕ) (h : H) : Finset ℕ :=
  if h ∈ fixed x d then {2*m+(x h-1)}
  else if x h = 0 then (if d h = 0 then range (3*m) else range m)
  else if d h = 0 then (range m).image (m + ·) else (range m).image (2*m + ·)

def pack (m : ℕ) (x d : H → ℕ) := Fintype.piFinset (palette m x d)

lemma mass (m : ℕ) (x d : H → ℕ) :
    (pack m x d).card * (3^width x d * m^(overlap x d - 1)) =
      (3*m)^Fintype.card H := by
  have loc (h : H) : (palette m x d h).card * (if 0 < x h ∨ 0 < d h then 3 else 1) *
      (if h ∈ fixed x d then m else 1) = 3*m := by
    by_cases f : h ∈ fixed x d
    · have s := (mem_filter.mp (mem_filter.mp f).1).2
      simp [palette,f,s.1,mul_comm]
    have inj (a : ℕ) : Function.Injective (a + ·) := fun _ _ e => Nat.add_left_cancel e
    by_cases hx : x h = 0 <;> by_cases hd : d h = 0 <;>
      simp [palette,f,hx,hd,Nat.pos_of_ne_zero,card_image_of_injective _ (inj _),mul_comm]
  have eq := prod_congr (s₁ := (univ : Finset H)) rfl (fun h _ => loc h)
  rw [prod_mul_distrib,prod_mul_distrib,
      ← prod_filter (fun h => 0 < x h ∨ 0 < d h) (fun _ => 3),
      ← prod_filter (fun h => h ∈ fixed x d) (fun _ => m),
      prod_const,prod_const,prod_const,card_univ] at eq
  rw [pack,Fintype.card_piFinset,← mul_assoc,← count]
  simpa [width] using eq

lemma role {m : ℕ} {x d : H → ℕ} {h : H} {z : ℕ}
    (cap : 0 < d h → x h ≤ m) (hz : z ∈ palette m x d h) :
    z < 3*m ∧ (0 < d h → x h = 0 → z < m) ∧
    (0 < x h → d h = 0 → m ≤ z ∧ z < 2*m) ∧
    (0 < x h → 0 < d h → 2*m ≤ z) := by
  by_cases f : h ∈ fixed x d
  · have s := (mem_filter.mp (mem_filter.mp f).1).2
    simp [palette,f] at hz
    omega
  by_cases a : x h = 0 <;> by_cases b : d h = 0 <;>
    simp [palette,f,a,b] at hz <;> omega

lemma conflict {m : ℕ} {x d y e : H → ℕ} {h : H} {z : ℕ}
    (cx : 0 < d h → x h ≤ m) (cy : 0 < e h → y h ≤ m)
    (own : 0 < d h → x h < d h) (hit : 0 < d h ∧ d h ≤ y h)
    (a : z ∈ palette m x d h) (b : z ∈ palette m y e h) :
    h ∈ shared x d ∧ h ∈ shared y e ∧ x h < y h ∧
    ¬ (h ∈ fixed x d ∧ h ∈ fixed y e) := by
  have r := role cx a
  have s := role cy b
  have hx : 0 < x h := by omega
  have hy : 0 < y h := by omega
  refine ⟨mem_filter.mpr ⟨mem_univ _,hx,hit.1⟩,mem_filter.mpr ⟨mem_univ _,hy,by omega⟩,by omega,?_⟩
  rintro ⟨f,g⟩
  simp [palette,f] at a
  simp [palette,g] at b
  omega

lemma disjoint_volume {m : ℕ} (x d : I → H → ℕ)
    (cap : ∀ i h, 0 < d i h → x i h ≤ m)
    (own : ∀ i h, 0 < d i h → x i h < d i h)
    (cross : ∀ i j, i ≠ j → ∃ h, 0 < d i h ∧ d i h ≤ x j h) :
    (∑ i, (pack m (x i) (d i)).card) ≤ (3*m)^Fintype.card H := by
  have dj : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => pack m (x i) (d i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨a,ha⟩ := cross i j ne
    obtain ⟨b,hb⟩ := cross j i ne.symm
    have e := Fintype.mem_piFinset.mp hi
    have f := Fintype.mem_piFinset.mp hj
    obtain ⟨ai,aj,la,na⟩ := conflict (cap i a) (cap j a) (own i a) ha (e a) (f a)
    obtain ⟨bj,bi,lb,nb⟩ := conflict (cap j b) (cap i b) (own j b) hb (f b) (e b)
    rcases lt_trichotomy (Fintype.equivFin H a) (Fintype.equivFin H b) with l|l|l
    · exact nb ⟨mem_filter.mpr ⟨bj,a,aj,l⟩,mem_filter.mpr ⟨bi,a,ai,l⟩⟩
    · exact la.not_ge (((Fintype.equivFin H).injective l).symm ▸ lb.le)
    · exact na ⟨mem_filter.mpr ⟨ai,b,bi,l⟩,mem_filter.mpr ⟨aj,b,bj,l⟩⟩
  have sub : (univ.biUnion fun i => pack m (x i) (d i)) ⊆
      Fintype.piFinset (fun _ : H => range (3*m)) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    apply Fintype.mem_piFinset.mpr
    exact fun j => mem_range.mpr (role (cap i j) (Fintype.mem_piFinset.mp hi j)).1
  have h := card_le_card sub
  rw [card_biUnion dj,Fintype.card_piFinset] at h
  simpa using h

theorem size {m u t : ℕ} (hm : 0 < m) (x d : I → H → ℕ)
    (cap : ∀ i h, 0 < d i h → x i h ≤ m)
    (own : ∀ i h, 0 < d i h → x i h < d i h)
    (cross : ∀ i j, i ≠ j → ∃ h, 0 < d i h ∧ d i h ≤ x j h)
    (w : ∀ i, width (x i) (d i) ≤ u) (o : ∀ i, overlap (x i) (d i) ≤ t) :
    Fintype.card I ≤ 3^u * m^(t-1) := by
  have pos : 0 < (3*m)^Fintype.card H := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _i : I, (3*m)^Fintype.card H := by simp
    _ ≤ ∑ i, (pack m (x i) (d i)).card * (3^u * m^(t-1)) := by
      apply sum_le_sum
      intro i _
      rw [← mass m (x i) (d i)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (w i))
        (Nat.pow_le_pow_right hm (Nat.sub_le_sub_right (o i) _)))
    _ ≤ _ := by
      rw [← sum_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (disjoint_volume x d cap own cross)
/-- A test may contain many clauses. A failed test has at least one
bounded-width violated clause which every plan passing the test meets. -/
theorem compress {S : Type} {m u t : ℕ} (hm : 0 < m)
    (admissible : (H → ℕ) → Prop) (pass : S → (H → ℕ) → Prop)
    (clause : ∀ s x, admissible x → ¬ pass s x →
      ∃ d : H → ℕ, width x d ≤ u ∧ overlap x d ≤ t ∧
        (∀ h, 0 < d h → x h ≤ m) ∧
        (∀ h, 0 < d h → x h < d h) ∧
        (∀ y, admissible y → pass s y → ∃ h, 0 < d h ∧ d h ≤ y h))
    (all : Finset S) :
    ∃ kept ⊆ all, kept.card ≤ 3^u * m^(t-1) ∧
      ∀ x, admissible x → (∀ s ∈ kept, pass s x) → ∀ s ∈ all, pass s x := by
  classical
  induction all using Finset.strongInductionOn with
  | _ R ih =>
    by_cases priv : ∀ i : R, ∃ x, admissible x ∧ ¬ pass i.val x ∧
        ∀ j ∈ R, j ≠ i.val → pass j x
    · choose x hx bad rest using priv
      choose d w o cap own hit using fun i : R => clause i.val (x i) (hx i) (bad i)
      have cross (i j : R) (ne : i ≠ j) : ∃ h, 0 < d i h ∧ d i h ≤ x j h :=
        hit i (x j) (hx j) (rest j i.val i.property (fun e => ne (Subtype.ext e)))
      have bound := size hm x d cap own cross w o
      exact ⟨R, Subset.rfl, by simpa using bound, fun _ _ h => h⟩
    push Not at priv
    obtain ⟨i,drop⟩ := priv
    obtain ⟨K,sub,n,ok⟩ := ih (R.erase i.val) (erase_ssubset i.property)
    refine ⟨K, sub.trans (erase_subset _ _), n, ?_⟩
    intro x hx passes j hj
    have keep (s) (hs : s ∈ R) (ne : s ≠ i.val) : pass s x :=
      ok x hx passes s (mem_erase.mpr ⟨ne,hs⟩)
    by_cases e : j = i.val
    · subst j
      by_contra h
      obtain ⟨a,ha,ne,no⟩ := drop x hx h
      exact no (keep a ha ne)
    exact keep j hj e
#print axioms compress
#print axioms size
end
end Pivot
