import PairTau
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Cofactor extraction for a singular family of rows. Complete a
maximal subfamily to a nonsingular bounded matrix, then vary one
complementary row. -/
namespace ShortKernel
open Finset Matrix
open scoped Classical

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]

lemma column_bound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix κ κ R) (B : κ → R) (small : ∀ i j, |A i j| ≤ B j) :
    |A.det| ≤ (Nat.factorial (Fintype.card κ):R) * ∏ j, B j := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ : Equiv.Perm κ, ∏ j, B j)
  · apply sum_le_sum
    intro σ _
    rw [abs_mul,abs_unit_intCast,one_mul,abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => small (σ j) j)
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

lemma determinant (A : Matrix κ κ ℤ) (H : ℕ) (small : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card κ).factorial*H^(Fintype.card κ) := by
  have s (i j : κ) : |A i j| ≤ (H:ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast small i j
  have h := column_bound A (fun _ => (H:ℤ)) s
  rw [prod_const,card_univ,← Int.natCast_natAbs] at h
  exact_mod_cast h

lemma expansion (A : Matrix κ κ ℤ) (j : κ) (x : κ → ℤ) :
    (A.updateRow j x).det = ∑ i, x i*A.adjugate i j := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  simp [mulVec,dotProduct,mul_comm]

def singular (s : Finset ι) (r : ι → κ → ℤ) :=
  ∀ A : Matrix κ κ ℤ, (∀ i, ∃ t ∈ s, A i = r t) → A.det = 0

theorem short {s : Finset ι} {r : ι → κ → ℤ} {H : ℕ}
    (hp : 1 ≤ H) (small : ∀ t ∈ s, ∀ j, (r t j).natAbs ≤ H) (h : singular s r) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ (∀ j, (v j).natAbs ≤ (Fintype.card κ).factorial*H^(Fintype.card κ)) ∧
      ∀ t ∈ s, ∑ j, r t j*v j = 0 := by
  let ok (T : Finset κ) := ∃ A : Matrix κ κ ℤ, A.det ≠ 0 ∧
    (∀ i j, (A i j).natAbs ≤ H) ∧ ∀ i ∈ T, ∃ t ∈ s, A i = r t
  have empty : ok ∅ := by
    refine ⟨1,by simp,fun i j => ?_,by simp⟩
    rw [one_apply]
    split <;> simp [hp]
  obtain ⟨T,ht,maxi⟩ := (univ.filter ok).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨A,nz,bd,keep⟩ := (mem_filter.mp ht).2
  have miss : ∃ i, i ∉ T := by
    by_contra! all
    exact nz (h A (fun i => keep i (all i)))
  obtain ⟨i,hi⟩ := miss
  refine ⟨fun j => A.adjugate j i,?_,?_,?_⟩
  · intro e
    apply nz
    have ei := expansion A i (A i)
    rw [updateRow_eq_self] at ei
    rw [ei]
    exact sum_eq_zero (fun j _ => by rw [show A.adjugate j i = 0 from congrFun e j,mul_zero])
  · intro j
    dsimp only
    rw [adjugate_apply]
    apply determinant
    intro a b
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split <;> simp [hp]
    exact bd _ _
  intro t ht
  rw [← expansion]
  by_contra e
  have good : ok (insert i T) := by
    refine ⟨A.updateRow i (r t),e,?_,?_⟩
    · intro a b
      rw [updateRow_apply]
      split
      · exact small t ht b
      exact bd a b
    intro a ha
    rcases mem_insert.mp ha with rfl|k
    · exact ⟨t,ht,updateRow_self⟩
    rw [updateRow_ne (by rintro rfl; contradiction : a ≠ i)]
    exact keep a k
  have no := maxi _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_insert_of_notMem hi] at no
  omega

end ShortKernel
