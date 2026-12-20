import PairCubic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity

/-! Counting lines of slope a/b for a single cubic value k. -/
namespace PairBound
open Finset Polynomial
open scoped Classical
noncomputable section

def line (a : ℤ) (b : ℕ) (p : Point) := (b:ℤ)*p.u - a*p.v
def simple {ι : Type} (p : ι → Point) (A : Finset ι) :=
  ∀ i ∈ A, ∀ j ∈ A, (p i).u*(p j).v = (p j).u*(p i).v → i = j

variable {ι : Type} {p : ι → Point} {A : Finset ι} {f : Cubic}
  {a t k : ℤ} {b W D : ℕ}

lemma oneline (inj : simple p A) (bp : 0 < b)
    (same : ∀ i ∈ A, line a b (p i) = t) :
    Set.InjOn (fun i => (p i).v) (A : Set ι) := by
  intro i hi j hj eq
  change (p i).v = (p j).v at eq
  have s := (same i hi).trans (same j hj).symm
  rw [line,line,eq] at s
  have e := mul_left_cancel₀ (by positivity : (b:ℤ) ≠ 0) (sub_left_inj.mp s)
  exact inj i hi j hj (by rw [e,eq])

lemma straight (inj : simple p A) (bp : 0 < b)
    (cop : IsCoprime (b:ℤ) a)
    (same : ∀ i ∈ A, line a b (p i) = t)
    (rangeV : ∀ i ∈ A, 0 ≤ (p i).v ∧ (p i).v ≤ W) :
    A.card ≤ W/b+1 := by
  let q (i : ι) := (p i).v / (b:ℤ)
  have pos : 0 < (b:ℤ) := by exact_mod_cast bp
  have maps : Set.MapsTo q (A : Set ι) (↑(Icc (0:ℤ) ↑(W/b))) := by
    intro i hi
    rw [mem_coe,mem_Icc,Int.natCast_ediv]
    exact ⟨Int.ediv_nonneg (rangeV i hi).1 pos.le,Int.ediv_le_ediv pos (rangeV i hi).2⟩
  have one : Set.InjOn q (A : Set ι) := by
    intro i hi j hj eq
    have m : (p i).v ≡ (p j).v [ZMOD (b:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      apply cop.dvd_of_dvd_mul_left
      refine ⟨(p j).u-(p i).u,?_⟩
      have e := (same i hi).trans (same j hj).symm
      unfold line at e
      linear_combination e
    apply oneline inj bp same hi hj
    change (p i).v%(b:ℤ) = (p j).v%(b:ℤ) at m
    unfold q at eq
    calc
      _ = (p i).v%b + b*((p i).v/b) := (Int.emod_add_mul_ediv ..).symm
      _ = _ := by rw [m,eq,Int.emod_add_mul_ediv]
  have h := card_le_card_of_injOn _ maps one
  rw [Int.card_Icc,sub_zero,← Int.natCast_succ,Int.toNat_natCast] at h
  exact h

lemma curved (inj : simple p A) (bp : 0 < b)
    (same : ∀ i ∈ A, line a b (p i) = t)
    (level : ∀ i ∈ A, f.eval (p i).u (p i).v = k)
    (ne : f.pencil a b t k ≠ 0) : A.card ≤ 3 := by
  have sub : (A.image (fun i => (p i).v)).val ⊆ (f.pencil a b t k).roots := by
    intro v hv
    rw [Finset.mem_val,mem_image] at hv
    obtain ⟨i,hi,rfl⟩ := hv
    exact (mem_roots ne).mpr (evaluating f (same i hi) (level i hi))
  have e := (card_le_degree_of_subset_roots sub).trans (degree_pencil f a b t k)
  rwa [card_image_of_injOn (oneline inj bp same)] at e

theorem fiber (inj : simple p A) (bp : 0 < b) (kn : k ≠ 0)
    (cop : IsCoprime (b:ℤ) a)
    (rangeV : ∀ i ∈ A, 0 ≤ (p i).v ∧ (p i).v ≤ W)
    (lines : ∀ i ∈ A, |line a b (p i)| ≤ D)
    (level : ∀ i ∈ A, f.eval (p i).u (p i).v = k) :
    A.card ≤ (2*D+1)*3 + (W/b+1) := by
  let F := fun i => f.pencil a b (line a b (p i)) k ≠ 0
  have lo : (A.filter F).card ≤ (2*D+1)*3 := by
    let g := fun i => line a b (p i)
    have maps : Set.MapsTo g (↑(A.filter F)) (↑(Icc (-(D:ℤ)) D)) :=
      fun i hi => mem_Icc.mpr (abs_le.mp (lines i (mem_filter.mp hi).1))
    rw [card_eq_sum_card_fiberwise maps]
    apply le_trans (b:=∑ _ ∈ Icc (-(D:ℤ)) D, 3)
    · apply sum_le_sum
      intro t _
      let S := (A.filter F).filter (fun i => g i = t)
      have sub : S ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
      rcases S.eq_empty_or_nonempty with empty|ne
      · change S.card ≤ 3
        simp [empty]
      obtain ⟨i,hi⟩ := ne
      have n : f.pencil a b t k ≠ 0 := by
        rw [← (mem_filter.mp hi).2]
        exact (mem_filter.mp (mem_filter.mp hi).1).2
      exact curved (fun i l j r => inj i (sub l) j (sub r)) bp
        (fun _ h => (mem_filter.mp h).2) (fun j h => level j (sub h)) n
    rw [sum_const,smul_eq_mul,Int.card_Icc]
    omega
  let E := A.filter (fun i => ¬F i)
  have hi : E.card ≤ W/b+1 := by
    rcases E.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨j,hj⟩ := ne
    have sub : E ⊆ A := filter_subset ..
    have zero (i : ι) (hi : i ∈ E) : f.pencil a b (line a b (p i)) k = 0 :=
      not_not.mp (mem_filter.mp hi).2
    have m (i : ι) (h : i ∈ E) : line a b (p i) = line a b (p j) :=
      unique f (by positivity) kn (zero i h) (zero j hj)
    exact straight (fun i l j r => inj i (sub l) j (sub r)) bp cop m
      (fun i h => rangeV i (sub h))
  rw [← card_filter_add_card_filter_not (s:=A) F]
  exact Nat.add_le_add lo hi

end
end PairBound
