import Rigidity.NecRank
/-! A bounded dual alphabet. Constants are independent of all rational
tests: a dual functional only needs to kill differences of cube points. -/
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}


def necFunctional (x : BitColumn k) (S : Finset (BitColumn k × BitColumn k))
    (f : (Fin k → ℚ) →ₗ[ℚ] ℚ) : Prop :=
  f (liftBits x) = 1 ∧ ∀ p ∈ S, f (liftBits p.1) = f (liftBits p.2)

def necDualBound (k : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (V : RowSpace k) (x : BitColumn k), liftBits x ∉ V →
    ∃ f : (Fin k → ℚ) →ₗ[ℚ] ℚ, f (liftBits x) = 1 ∧
      (∀ y z, liftBits y - liftBits z ∈ V → f (liftBits y) = f (liftBits z)) ∧
      ∀ y, |(f (liftBits y) : ℝ)| ≤ C

theorem nec_dual_exists (k : ℕ) : ∃ C : ℝ, necDualBound k C := by
  let P := BitColumn k × Finset (BitColumn k × BitColumn k)
  have h : ∀ z : P, ∃ f : (Fin k → ℚ) →ₗ[ℚ] ℚ,
      (∃ g, necFunctional z.1 z.2 g) → necFunctional z.1 z.2 f := by
    intro z
    by_cases e : ∃ g, necFunctional z.1 z.2 g
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun q => (e q).elim⟩
  choose L hL using h
  let f (p : P × BitColumn k) := |((L p.1) (liftBits p.2) : ℝ)|
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro V x hx
  let S := univ.filter (fun p : BitColumn k × BitColumn k => liftBits p.1 - liftBits p.2 ∈ V)
  obtain ⟨g,hg,hV⟩ := exists_le_ker_of_notMem hx
  have hq : necFunctional x S ((g (liftBits x))⁻¹ • g) := by
    constructor
    · simp [hg]
    intro p hp
    have hh := hV (mem_filter.mp hp).2
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
    simp [hh]
  obtain ⟨h1,h2⟩ := hL (x,S) ⟨_,hq⟩
  exact ⟨L (x,S),h1,fun y z h => h2 (y,z) (mem_filter.mpr ⟨mem_univ _,h⟩),
    fun y => (hC (Set.mem_range_self ((x,S),y))).trans (le_max_right _ _)⟩

def necCell (t : Fin (r+1) → ℝ) (b T : ℝ) (i : Fin (r+1)) (m : ℕ) :=
  exp (T*necNext t b i) < m ∧ (m:ℝ) ≤ exp (T*t i)

theorem nec_cell_unique {t : Fin (r+1) → ℝ} {b T : ℝ} (ht : Antitone t)
    (hT : 0 < T) {i j : Fin (r+1)} {m : ℕ}
    (hi : necCell t b T i m) (hj : necCell t b T j m) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.1.not_ge (hj.2.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (nec_next_upper ht h) hT.le))))
  · exact h
  · exact False.elim (hj.1.not_ge (hi.2.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (nec_next_upper ht h) hT.le))))

theorem nec_cell_above {t : Fin (r+1) → ℝ} {b T : ℝ} {i : Fin (r+1)} {m : ℕ}
    (hu : (m:ℝ) ≤ exp (T*t 0)) (hl : exp (T*necNext t b i) < m) :
    ∃ j ≤ i, necCell t b T j m := by
  let S := (Iic i).filter (fun j => (m:ℝ) ≤ exp (T*t j))
  have h : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Fin.zero_le _),hu⟩⟩
  let j := S.max' h
  obtain ⟨hj,hj'⟩ := mem_filter.mp (max'_mem S h)
  have he : j ≤ i := mem_Iic.mp hj
  refine ⟨j,he,?_,hj'⟩
  rcases he.eq_or_lt with e|e
  · rwa [e]
  have hh : j.val < r := by omega
  rw [necNext,dite_eq_left hh]
  by_contra! hn
  have hne : (⟨j.val+1,by omega⟩ : Fin (r+1)) ≤ j :=
    le_max' S _ (mem_filter.mpr ⟨mem_Iic.mpr e,hn⟩)
  simp [Fin.le_def] at hne

structure NecSample {k r : ℕ} (v : Fin (r+1) → BitColumn k)
    (t : Fin (r+1) → ℝ) (b T : ℝ) (A : Finset ℕ) where
  a : Fin (r+1) → ℕ
  x : ℕ → BitColumn k
  inj : Function.Injective a
  active : ∀ p, a p ∈ A
  index : ∀ p, x (a p) = v p
  upper : ∀ p, (a p:ℝ) ≤ exp (T*t p)
  lower : ∀ p, exp (T*t p - 2) ≤ (a p:ℝ)-1
  high : ∀ m ∈ A, exp (T*t 0) < m → liftBits (x m) ∈ diagonalLine k
  low : ∀ m ∈ A, (m:ℝ) ≤ exp (T*b) → liftBits (x m) ∈ diagonalLine k
  supported : ∀ m ∈ A, ∀ i, necCell t b T i m → liftBits (x m) ∈ necSpan v i
  balance : (∑ m ∈ A, (m:ℚ) • liftBits (x m)) ∈ diagonalLine k

def necRest {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {b T : ℝ} {A : Finset ℕ} (w : NecSample v t b T A) :=
  A \ univ.image w.a

end
end Rigidity
