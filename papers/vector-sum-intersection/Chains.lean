import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! A sparse threshold version of the set-pairs argument. A zero demand
means absence. x is a private failing plan and d is a failed clause. -/
namespace Chains
open Finset
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

def width (x d : H → ℕ) := #{h | 0 < x h ∨ 0 < d h}
def overlap (x d : H → ℕ) := #{h | 0 < x h ∧ 0 < d h}

def palette (m s x d : ℕ) : Finset ℕ :=
  if x = 0 then (if d = 0 then range (4*m) else range m)
  else (if d = 0 then (range m).image (3*m + ·) else {m+x+s})

theorem localCount (m s x d : ℕ) :
    (palette m s x d).card * (if 0 < x ∨ 0 < d then 4 else 1) *
      (if 0 < x ∧ 0 < d then m else 1) = 4*m := by
  have inj : Function.Injective (3*m + ·) := by intro a b e; exact Nat.add_left_cancel e
  by_cases hx : x = 0 <;> by_cases hd : d = 0 <;>
    simp [palette,hx,hd,Nat.pos_of_ne_zero,card_image_of_injective _ inj] <;>
    omega

def box (m s : ℕ) (x d : H → ℕ) : Finset (H → ℕ) :=
  Fintype.piFinset fun h => palette m s (x h) (d h)

theorem volume (m s : ℕ) (x d : H → ℕ) :
    (box m s x d).card * 4^width x d * m^overlap x d = (4*m)^Fintype.card H := by
  have eq := prod_congr (s₁ := (univ : Finset H)) rfl
    (fun h _ => localCount m s (x h) (d h))
  rw [prod_mul_distrib, prod_mul_distrib,
      ← prod_filter (fun h => 0 < x h ∨ 0 < d h) (fun _ => 4),
      ← prod_filter (fun h => 0 < x h ∧ 0 < d h) (fun _ => m),
      prod_const, prod_const, prod_const, card_univ] at eq
  unfold box
  rw [Fintype.card_piFinset]
  exact eq

-- A shared colour and a successful cross-test put the shifts in strict order.
theorem order {m s t x d y e z : ℕ} (lt : t < m) (bs : y ≤ m)
    (self : 0 < d → x < d) (hit : 0 < d ∧ d ≤ y)
    (a : z ∈ palette m s x d) (b : z ∈ palette m t y e) : t < s := by
  have up : z < m+d+s := by
    by_cases hx : x = 0
    · simp [palette,hx,hit.1.ne'] at a
      omega
    · simp [palette,hx,hit.1.ne'] at a
      have := self hit.1
      omega
  have down : m+y+t ≤ z := by
    have hy : y ≠ 0 := by omega
    by_cases he : e = 0
    · simp [palette,hy,he] at b
      obtain ⟨w,_,hw⟩ := b
      omega
    · simp [palette,hy,he] at b
      omega
  omega

def shifts (m : ℕ) (x d : H → ℕ) :=
  range (if overlap x d = 0 then 1 else m)

def pack (m : ℕ) (x d : H → ℕ) :=
  (shifts m x d).biUnion fun s => box m s x d

omit [DecidableEq H] in
theorem shift_lt {m s : ℕ} (hm : 0 < m) {x d : H → ℕ} (h : s ∈ shifts m x d) :
    s < m := by
  unfold shifts at h
  rw [mem_range] at h
  split at h <;> omega

theorem mass (m : ℕ) (hm : 0 < m) (x d : H → ℕ) :
    (pack m x d).card * (4^width x d * m^(overlap x d - 1)) =
      (4*m)^Fintype.card H := by
  have dj : (↑(shifts m x d) : Set ℕ).PairwiseDisjoint (fun s => box m s x d) := by
    intro a ha b hb ne
    change a ∈ shifts m x d at ha
    change b ∈ shifts m x d at hb
    apply disjoint_left.mpr
    intro z za zb
    by_cases h : overlap x d = 0
    · simp [shifts,h] at ha hb
      omega
    unfold overlap at h
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have pos := (mem_filter.mp hj).2
    have e := Fintype.mem_piFinset.mp za j
    have f := Fintype.mem_piFinset.mp zb j
    simp [palette,pos.1.ne',pos.2.ne'] at e f
    omega
  unfold pack
  rw [card_biUnion dj, sum_mul]
  by_cases h : overlap x d = 0
  · simp only [shifts,h, ite_true, sum_range_one, Nat.zero_sub, pow_zero, mul_one]
    simpa [h] using volume m 0 x d
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [sum_mul]
  have hh : overlap x d - 1 + 1 = overlap x d := by omega
  calc
    _ = ∑ _s ∈ shifts m x d, (4*m)^Fintype.card H := by
      apply sum_congr rfl
      intro s _
      rw [mul_assoc, mul_assoc, ← pow_succ, hh, ← mul_assoc]
      exact volume m s x d
    _ = _ := by simp [shifts,h,mul_comm]


/-- Random-chain packing, using exact integer volumes. -/
theorem disjoint_volume {m : ℕ} (hm : 0 < m) (x d : I → H → ℕ)
    (cap : ∀ i h, x i h ≤ m)
    (own : ∀ i h, 0 < d i h → x i h < d i h)
    (cross : ∀ i j, i ≠ j → ∃ h, 0 < d i h ∧ d i h ≤ x j h) :
    (∑ i, (pack m (x i) (d i)).card) ≤ (4*m)^Fintype.card H := by
  have dj : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => pack m (x i) (d i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨s,hs,hz⟩ := mem_biUnion.mp hi
    obtain ⟨t,ht,hw⟩ := mem_biUnion.mp hj
    obtain ⟨a,ha⟩ := cross i j ne
    obtain ⟨b,hb⟩ := cross j i ne.symm
    have e := Fintype.mem_piFinset.mp hz
    have f := Fintype.mem_piFinset.mp hw
    exact (order (shift_lt hm ht) (cap j a) (own i a) ha (e a) (f a)).not_ge
      (order (shift_lt hm hs) (cap i b) (own j b) hb (f b) (e b)).le
  have sub : (univ.biUnion fun i => pack m (x i) (d i)) ⊆
      Fintype.piFinset (fun _ : H => range (4*m)) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨s,hs,hz'⟩ := mem_biUnion.mp hi
    have st := shift_lt hm hs
    apply Fintype.mem_piFinset.mpr
    intro j
    have e := Fintype.mem_piFinset.mp hz' j
    have := cap i j
    rw [mem_range]
    by_cases hx : x i j = 0
    · by_cases hd : d i j = 0 <;> simp [palette,hx,hd] at e <;> omega
    by_cases hd : d i j = 0
    · simp [palette,hx,hd] at e
      obtain ⟨w,_,hw⟩ := e
      omega
    · simp [palette,hx,hd] at e
      omega
  have h := card_le_card sub
  rw [card_biUnion dj,Fintype.card_piFinset] at h
  simpa using h

/-- An irredundant family has at most 4^u * m^(t-1) members.
u bounds the number of coordinates used on either side of a private pair,
t bounds those used on both sides, and subtraction truncates at zero. -/
theorem size {m u t : ℕ} (hm : 0 < m) (x d : I → H → ℕ)
    (cap : ∀ i h, x i h ≤ m)
    (own : ∀ i h, 0 < d i h → x i h < d i h)
    (cross : ∀ i j, i ≠ j → ∃ h, 0 < d i h ∧ d i h ≤ x j h)
    (w : ∀ i, width (x i) (d i) ≤ u) (o : ∀ i, overlap (x i) (d i) ≤ t) :
    Fintype.card I ≤ 4^u * m^(t-1) := by
  have pos : 0 < (4*m)^Fintype.card H := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _i : I, (4*m)^Fintype.card H := by simp
    _ ≤ ∑ i, (pack m (x i) (d i)).card * (4^u * m^(t-1)) := by
      apply sum_le_sum
      intro i _
      rw [← mass m hm (x i) (d i)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (w i))
        (Nat.pow_le_pow_right hm (Nat.sub_le_sub_right (o i) _)))
    _ ≤ _ := by
      rw [← sum_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (disjoint_volume hm x d cap own cross)


/-- A test may contain many clauses. A failed test has at least one
bounded-width violated clause which every plan passing the test meets. -/
theorem compress {S : Type} {m u t : ℕ} (hm : 0 < m)
    (admissible : (H → ℕ) → Prop) (pass : S → (H → ℕ) → Prop)
    (cap : ∀ x, admissible x → ∀ h, x h ≤ m)
    (clause : ∀ s x, admissible x → ¬ pass s x →
      ∃ d : H → ℕ, width x d ≤ u ∧ overlap x d ≤ t ∧
        (∀ h, 0 < d h → x h < d h) ∧
        (∀ y, admissible y → pass s y → ∃ h, 0 < d h ∧ d h ≤ y h))
    (all : Finset S) :
    ∃ kept ⊆ all, kept.card ≤ 4^u * m^(t-1) ∧
      ∀ x, admissible x → (∀ s ∈ kept, pass s x) → ∀ s ∈ all, pass s x := by
  classical
  induction all using Finset.strongInductionOn with
  | _ R ih =>
    by_cases priv : ∀ i : R, ∃ x, admissible x ∧ ¬ pass i.val x ∧
        ∀ j ∈ R, j ≠ i.val → pass j x
    · choose x hx bad rest using priv
      choose d w o own hit using fun i : R => clause i.val (x i) (hx i) (bad i)
      have cross (i j : R) (ne : i ≠ j) : ∃ h, 0 < d i h ∧ d i h ≤ x j h :=
        hit i (x j) (hx j) (rest j i.val i.property (fun e => ne (Subtype.ext e)))
      have bound := size hm x d (fun i => cap (x i) (hx i)) own cross w o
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
end Chains
