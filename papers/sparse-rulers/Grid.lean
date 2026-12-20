module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.EquivFin

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# Restricted difference sets on integer grids

No floating-point computations or external certificates are used.
The sides may be different, and all weights are unnormalized natural numbers.
-/
open Finset

public section

namespace Grid

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An integer point in the box with side lengths N. -/
abbrev Point (N : ι → ℕ) := ∀ i, Fin (N i + 1)

/-- Every signed displacement with bounded coordinates is realized by an ordered pair. -/
def Covers (N : ι → ℕ) (A B : Finset (Point N)) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |z i| ≤ (N i : ℤ)) →
    ∃ x ∈ A, ∃ y ∈ B, ∀ i, (x i : ℤ) - (y i : ℤ) = z i

def side (n x : ℕ) (b : Bool) : ℕ := if b then x else n - x

def weight (N : ι → ℕ) (s : ι → Bool) (x : Point N) : ℕ :=
  ∏ i, side (N i) (x i) (s i)

def neg (s : ι → Bool) : ι → Bool := fun i => !(s i)

def mass (N : ι → ℕ) (A : Finset (Point N)) (s : ι → Bool) :=
  ∑ x ∈ A, weight N s x

def charge (N : ι → ℕ) (k : ∀ i, Fin (N i)) :=
  ∏ i, N i * ((k i).val + 1)

def lag (N : ι → ℕ) (s : ι → Bool) (k : ∀ i, Fin (N i)) : ι → ℤ :=
  fun i => if s i then ((k i).val : ℤ) + 1 else -(((k i).val : ℤ) + 1)

lemma mass_all (N : ι → ℕ) (A : Finset (Point N)) :
    ∑ s, mass N A s = A.card * ∏ i, N i := by
  unfold mass
  rw [sum_comm]
  have point (x : Point N) : ∑ s, weight N s x = ∏ i, N i := by
    unfold weight
    rw [← Fintype.prod_sum (fun i b => side (N i) (x i) b)]
    apply prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp [side, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (x i).isLt)]
  simp [point]

lemma mass_neg (N : ι → ℕ) (A : Finset (Point N)) :
    ∑ s, mass N A (neg s) = A.card * ∏ i, N i := by
  have h : Function.Involutive (neg (ι := ι)) := by
    intro s
    funext i
    simp [neg]
  rw [← mass_all]
  exact Fintype.sum_equiv h.toPerm _ _ (fun _ => rfl)

lemma axis (n x y k : ℕ) (hx : x ≤ n) (hy : y ≤ n) (b : Bool)
    (h : (x : ℤ) - y = if b then (k : ℤ) + 1 else -((k : ℤ) + 1)) :
    n * (k + 1) ≤ side n x b * side n y (!b) := by
  cases b <;> simp only [side, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false] at *
  · have hxy : y = x + (k + 1) := by omega
    have t := Nat.mul_le_mul_left x hy
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  · have hxy : x = y + (k + 1) := by omega
    have t := Nat.mul_le_mul_left y hx
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith

lemma orthant {N : ι → ℕ} {A B : Finset (Point N)} (h : Covers N A B)
    (s : ι → Bool) : ∑ k, charge N k ≤ mass N A s * mass N B (neg s) := by
  have exists_pair (k : ∀ i, Fin (N i)) :
      ∃ p ∈ A ×ˢ B, ∀ i, (p.1 i : ℤ) - (p.2 i : ℤ) = lag N s k i := by
    have hlag : ∀ i, |lag N s k i| ≤ (N i : ℤ) := by
      intro i
      have := (k i).isLt
      unfold lag
      rw [abs_le]
      split <;> omega
    obtain ⟨x, hx, y, hy, hxy⟩ := h (lag N s k) hlag
    exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, hxy⟩
  choose witness mem equation using exists_pair
  have inj : Function.Injective witness := by
    intro k l hkl
    funext i
    apply Fin.ext
    have e := equation k i
    rw [hkl, equation l i] at e
    unfold lag at e
    split at e <;> omega
  let value (p : Point N × Point N) := weight N s p.1 * weight N (neg s) p.2
  calc
    ∑ k, charge N k ≤ ∑ k, value (witness k) := by
      apply sum_le_sum
      intro k _
      unfold value charge weight
      rw [← prod_mul_distrib]
      exact prod_le_prod fun i _ => axis _ _ _ _ (Nat.lt_succ_iff.mp ((witness k).1 i).isLt)
        (Nat.lt_succ_iff.mp ((witness k).2 i).isLt) (s i) (equation k i)
    _ = ∑ p ∈ univ.image witness, value p := (sum_image inj.injOn).symm
    _ ≤ ∑ p ∈ A ×ˢ B, value p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨k, _, rfl⟩ := mem_image.mp hp
        exact mem k
      · exact fun _ _ _ => Nat.zero_le _
    _ = mass N A s * mass N B (neg s) := by
      rw [sum_product, mass, mass, sum_mul_sum]


/-- Integer Cauchy bound in a form needing no square roots. -/
lemma aggregate {α : Type} [Fintype α] (u v : α → ℕ) (k : ℕ)
    (h : ∀ s, k ≤ u s * v s) :
    Fintype.card α ^ 2 * k ≤ (∑ s, u s) * ∑ s, v s := by
  have pair (s t : α) : 2 * k ≤ u s * v t + u t * v s := by
    have hp : k^2 ≤ u s * v t * (u t * v s) := by
      calc
        k^2 = k*k := by ring
        _ ≤ u s * v s * (u t * v t) := Nat.mul_le_mul (h s) (h t)
        _ = _ := by ring
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    rcases le_total (u s * v t) (u t * v s) with rel | rel
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le rel
      rw [hl] at hp ⊢
      nlinarith
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le rel
      rw [hl] at hp ⊢
      nlinarith
  have b : ∑ _s : α, ∑ _t : α, 2*k ≤ ∑ s, ∑ t, (u s * v t + u t * v s) :=
    sum_le_sum fun s _ => sum_le_sum fun t _ => pair s t
  have r : (∑ s, ∑ t, u t * v s) = ∑ s, ∑ t, u s * v t := sum_comm
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, r] at b
  rw [sum_mul_sum]
  rw [show Fintype.card α * (Fintype.card α * (2*k)) =
    2*(Fintype.card α ^ 2 * k) by ring] at b
  omega

lemma charge_all (N : ι → ℕ) :
    Fintype.card (ι → Bool) ^ 2 * (∑ k, charge N k) =
      (∏ i, 2 * (N i + 1)) * (∏ i, N i) ^ 2 := by
  have each (n : ℕ) : 2^2 * (∑ k : Fin n, n * (k.val + 1)) =
      2 * (n + 1) * n ^ 2 := by
    have hs := sum_range_id_mul_two (n + 1)
    rw [sum_range_succ', Nat.add_sub_cancel, add_zero] at hs
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => j + 1) n]
    calc
      _ = 2 * n * ((∑ j ∈ range n, (j+1))*2) := by ring
      _ = _ := by rw [hs]; ring
  unfold charge
  rw [← Fintype.prod_sum (fun i (k : Fin (N i)) => N i * (k.val+1))]
  have c : Fintype.card (ι → Bool) = ∏ _i : ι, (2 : ℕ) := by
    simp
  rw [c, ← prod_pow, ← prod_mul_distrib, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => each (N i)

/-- Sharp lower bound for two sets of marks in a rectangular box. -/
theorem lower {N : ι → ℕ} (hn : ∀ i, 0 < N i)
    {A B : Finset (Point N)} (h : Covers N A B) :
    (∏ i, 2 * (N i + 1)) ≤ A.card * B.card := by
  have b := aggregate (mass N A) (fun s => mass N B (neg s))
    (∑ k, charge N k) (orthant h)
  rw [charge_all, mass_all, mass_neg] at b
  have pos : 0 < (∏ i, N i) ^ 2 := pow_pos (prod_pos fun i _ => hn i) _
  apply (mul_le_mul_iff_of_pos_right pos).mp
  calc
    _ ≤ _ := b
    _ = _ := by ring


def values (n : ℕ) (b : Bool) : Finset (Fin (n + 1)) :=
  if b then univ else {0, Fin.last n}

/-- On each axis, keep either the whole interval or just its two endpoints. -/
def box (N : ι → ℕ) (s : ι → Bool) : Finset (Point N) :=
  Fintype.piFinset fun i => values (N i) (s i)

lemma span_axis (n : ℕ) (z : ℤ) (hz : |z| ≤ (n : ℤ)) :
    ∃ x ∈ values n true, ∃ y ∈ values n false, (x : ℤ) - (y : ℤ) = z := by
  rw [abs_le] at hz
  by_cases h : 0 ≤ z
  · exact ⟨⟨z.toNat, by omega⟩, by simp [values], 0, by simp [values], by simp; omega⟩
  · exact ⟨⟨((n : ℤ) + z).toNat, by omega⟩, by simp [values], Fin.last n,
      by simp [values], by simp; omega⟩

lemma either_axis (n : ℕ) (z : ℤ) (hz : |z| ≤ (n : ℤ)) (b : Bool) :
    ∃ x ∈ values n b, ∃ y ∈ values n (!b), (x : ℤ) - (y : ℤ) = z := by
  cases b
  · obtain ⟨x, hx, y, hy, hxy⟩ := span_axis n (-z) (by rwa [abs_neg])
    exact ⟨y, hy, x, hx, by omega⟩
  · exact span_axis n z hz

theorem covers_box (N : ι → ℕ) (s : ι → Bool) : Covers N (box N s) (box N (neg s)) := by
  intro z hz
  choose x hx y hy hxy using fun i => either_axis (N i) (z i) (hz i) (s i)
  exact ⟨x, Fintype.mem_piFinset.mpr hx, y, Fintype.mem_piFinset.mpr hy, hxy⟩

lemma size_axis (n : ℕ) (hn : 0 < n) (b : Bool) :
    (values n b).card = if b then n+1 else 2 := by
  have diff : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  cases b <;> simp [values, card_pair diff]

lemma size_box (N : ι → ℕ) (hn : ∀ i, 0 < N i) (s : ι → Bool) :
    (box N s).card = ∏ i, if s i then N i + 1 else 2 := by
  rw [box, Fintype.card_piFinset]
  exact prod_congr rfl (fun i _ => size_axis _ (hn i) _)

theorem optimal_box (N : ι → ℕ) (hn : ∀ i, 0 < N i) (s : ι → Bool) :
    (box N s).card * (box N (neg s)).card = ∏ i, 2 * (N i + 1) := by
  rw [size_box N hn, size_box N hn, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold neg
  cases h : s i <;> simp [mul_comm]

/-- The exact two-set minimum, with every coordinate required, including zero. -/
theorem two_set_minimum (N : ι → ℕ) (hn : ∀ i, 0 < N i) :
    IsLeast {n : ℕ | ∃ A B : Finset (Point N), Covers N A B ∧ A.card * B.card = n}
      (∏ i, 2 * (N i + 1)) := by
  let s : ι → Bool := fun _ => true
  refine ⟨⟨_, _, covers_box N s, optimal_box N hn s⟩, ?_⟩
  rintro n ⟨A, B, h, rfl⟩
  exact lower hn h

/-- A ruler is one set whose internal differences suffice. -/
theorem union_covers (N : ι → ℕ) (s : ι → Bool) :
    Covers N (box N s ∪ box N (neg s)) (box N s ∪ box N (neg s)) := by
  intro z hz
  obtain ⟨x, hx, y, hy, e⟩ := covers_box N s z hz
  exact ⟨x, mem_union_left _ hx, y, mem_union_right _ hy, e⟩


abbrev cube (d n : ℕ) : Fin d → ℕ := fun _ => n

def sizes (d n : ℕ) : Set ℕ :=
  {r | ∃ A : Finset (Point (cube d n)), Covers (cube d n) A A ∧ A.card = r}

/-- Minimum size of a single ruler, the number usually written F_d(n). -/
noncomputable def marks (d n : ℕ) := sInf (sizes d n)

lemma attains (d n : ℕ) : marks d n ∈ sizes d n :=
  Nat.sInf_mem ⟨_, _, union_covers (cube d n) (fun _ => true), rfl⟩

theorem marks_lower (d n : ℕ) (hn : 0 < n) :
    (2 * (n+1)) ^ d ≤ marks d n ^ 2 := by
  obtain ⟨A, hA, eq⟩ := attains d n
  rw [← eq, sq]
  simpa [cube] using lower (N := cube d n) (fun _ => hn) hA

/-- Split the axes into groups of any two prescribed sizes. -/
lemma marks_split (d n a b : ℕ) (hn : 0 < n) (hd : a + b = d) :
    marks d n ≤ (n+1)^a * 2^b + 2^a * (n+1)^b := by
  let e : Fin a ⊕ Fin b ≃ Fin d := Fintype.equivOfCardEq (by simp [hd])
  let s : Fin d → Bool := fun i => Sum.isLeft (e.symm i)
  have size : (box (cube d n) s).card = (n+1)^a * 2^b := by
    rw [size_box _ (fun _ => hn)]
    rw [← Fintype.prod_equiv e (fun j => if j.isLeft then n+1 else 2) _
      (by intro i; simp [s]), Fintype.prod_sum_type]
    simp
  have other : (box (cube d n) (neg s)).card = 2^a * (n+1)^b := by
    rw [size_box _ (fun _ => hn)]
    rw [← Fintype.prod_equiv e (fun j => if j.isLeft then 2 else n+1) _
      (by intro i; cases i <;> simp [neg, s]), Fintype.prod_sum_type]
    simp
  rw [← size, ← other]
  apply le_trans _ (card_union_le _ _)
  exact Nat.sInf_le (s := sizes d n) ⟨_, union_covers (cube d n) s, rfl⟩

/-- A dimension-independent multiplicative constant for a fixed side length. -/
theorem marks_upper (d n : ℕ) (hn : 0 < n) :
    marks d n ^ 2 ≤ (n+3)^2 * (2 * (n+1)) ^ d := by
  let a := d/2
  have bound : marks d n ≤ (n+3) * (2 * (n+1))^a := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have hd : a+a = d := by unfold a; omega
      apply le_trans (marks_split d n a a hn hd)
      rw [mul_pow]
      nlinarith [Nat.zero_le (n * ((n+1)^a * 2^a))]
    · have hd : a+(a+1) = d := by unfold a; omega
      apply le_trans (marks_split d n a (a+1) hn hd)
      rw [mul_pow, pow_succ, pow_succ]
      exact le_of_eq (by ring)
  calc
    _ ≤ ((n+3) * (2 * (n+1))^a)^2 := Nat.pow_le_pow_left bound 2
    _ = (n+3)^2 * (2 * (n+1)) ^ (a*2) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold a; omega))

end Grid
