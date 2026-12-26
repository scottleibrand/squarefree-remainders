import ScreenParents

/-! A combinatorial transfer principle, valid for any selected
subfamily of viable choices. Many unused positions give almost equal
multiplicities. With few unused positions the unique cut group controls
the loss instead. -/
namespace Screen
open Finset BinaryLayer Filter
open Spread (size size_mono size_nonneg)
open PlusRow (incidence)
open scoped Classical
noncomputable section
variable {h n k j : ℕ} {F : Finset (Finset ℕ)} {δ η : ℝ}

lemma limited (inc : F ⊆ viable h k n) (fit : k+j ≤ h) :
    size F - incidence (viable h (k+j) n) F ≤ ((k+j).choose j:ℝ) := by
  refine (sub_le_sub_left ?_ _).trans (Terminal.cut inc fit).2
  apply sum_le_sum
  intro s _
  exact size_mono fun t ht => mem_filter.mpr
    ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩

lemma small_atom (ep : 0 < η) (j : ℕ) :
    ∃ N : ℕ, ∀ h k n : ℕ, N ≤ k → k+j+2 ≤ h → 2^h ≤ n →
      ((k+j).choose j:ℝ) ≤ η*size (viable h k n) := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (Terminal.tiny ep j)
  refine ⟨N,?_⟩
  intro h k n ge fit low
  have sub : viable (k+j+2) k n ⊆ viable h k n := by
    intro s hs
    obtain ⟨m,lt⟩ := mem_filter.mp hs
    obtain ⟨l,sz⟩ := layer_mem.mp m
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨l.trans (slots_mono fit),sz⟩,lt⟩
  exact (t (k+j+2) (by omega) k n rfl ((Nat.pow_le_pow_right (by decide) fit).trans low)).trans
    (mul_le_mul_of_nonneg_left (size_mono sub) ep.le)

theorem bridge (ep : 0 < η) (j : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ N : ℕ, ∀ h k n : ℕ, N ≤ k → k+j+2 ≤ h → 2^h ≤ n →
      ∀ F ⊆ viable h k n,
        incidence (viable h (k+j) n) F ≤ θ*incidence (viable h (k+j) n) (viable h k n) →
        size F ≤ η*size (viable h k n) := by
  let δ := η/2
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨M,big⟩ := exists_nat_gt (2*(j:ℝ)/δ)
  let Z : ℝ := (M+j).choose j
  have zp : 1 ≤ Z := by
    unfold Z
    exact_mod_cast (show 1 ≤ (M+j).choose j from Nat.choose_pos (by omega : j ≤ M+j))
  have pos : 0 < Z := zero_lt_one.trans_le zp
  let θ := δ/Z
  have tp : 0 < θ := by unfold θ;positivity
  have te : θ ≤ δ := div_le_self dp.le zp
  obtain ⟨N,atom⟩ := small_atom dp j
  refine ⟨θ,tp,N,?_⟩
  intro h k n ge fit low F inc small
  let V := viable h k n
  let D := viable h (k+j) n
  let A : ℝ := (h-k).choose j
  have p : 0 < A := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have v : 0 ≤ size V := size_nonneg _
  have up : incidence D V ≤ size V * A :=
    PlusRow.upper (filter_subset ..) (filter_subset ..)
  have w : incidence D F ≤ θ*(size V*A) := small.trans (mul_le_mul_of_nonneg_left up tp.le)
  have eq : η = 2*δ := by unfold δ;ring
  by_cases many : M+j ≤ h-k
  · have room : 2*(j:ℝ) ≤ δ*((h:ℝ)-k-j) := by
      rw [mul_comm δ,← div_le_iff₀ dp]
      refine big.le.trans ?_
      rw [le_sub_iff_add_le,le_sub_iff_add_le]
      exact_mod_cast (show M+j+k ≤ h by omega)
    have z : size F*A - incidence D F ≤ δ*(size V*A) :=
      (PlusRow.lost (j:=j) (F:=D) (filter_subset ..) inc).2.trans
        (PlusRow.missing low (by omega : k+j < h) room)
    have a := w.trans (mul_le_mul_of_nonneg_right te (mul_nonneg v p.le))
    apply le_of_mul_le_mul_right _ p
    change size F*A ≤ η*size V*A
    rw [eq]
    linarith only [a,z]
  have le : A ≤ Z := by unfold A Z;exact_mod_cast Nat.choose_le_choose j (by omega : h-k ≤ M+j)
  have bill : incidence D F ≤ δ*size V := w.trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le v) tp.le).trans_eq
      (by unfold θ;field_simp))
  have cap : size F-incidence D F ≤ δ*size V :=
    (limited inc (by omega : k+j ≤ h)).trans (atom h k n ge fit low)
  change size F ≤ η*size V
  rw [eq]
  linarith only [bill,cap]

#print axioms bridge
end
end Screen
