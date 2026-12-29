import Outgrow

/-! An intrinsic critical exponent expressed entirely in terms of
finite price blocks. The constant 8 pays for an incoming connector.
No use of the value or existence of Yoon's exponent is needed. -/
namespace Ties
open Real Finset
noncomputable section
variable {p μ : Word → ℝ} {r : Word} {n : ℕ} {s d lo hi : ℝ}

def competitors : Set ℝ :=
  {s | ∃ r n p, Block r n p ∧ 1 < volume 8 r n p s}

def blockExponent : ℝ := sSup competitors

lemma level_inv (H : Growth p) (e : r.length ≤ n) :
    ∑ i ∈ cut r (level n), (p i)⁻¹ ≤ (p r)⁻¹ := by
  induction h : n-r.length generalizing r with
  | zero =>
    have u : cut r (level n) = {r} := by
      ext x
      simp only [mem_cut,level_mem,mem_singleton]
      exact ⟨fun g => (g.2.eq_of_length (by omega)).symm,
        by rintro rfl; exact ⟨by omega,List.prefix_refl _⟩⟩
    rw [u,sum_singleton]
  | succ k ih =>
    obtain ⟨u,v⟩ := partition_level (show r.length < n by omega)
    have a (b : Bool) : ∑ x ∈ cut (r++[b]) (level n), (p x)⁻¹ ≤ (p r)⁻¹/2 := by
      apply le_trans (ih (r:=r++[b]) (by simp; omega) (by simp; omega))
      rw [←one_div,←one_div,div_div]
      exact one_div_le_one_div_of_le (by have := H.pos r; positivity)
        (by linarith [H.lower r b,H.pos r])
    rw [u,sum_union v]
    exact (add_le_add (a false) (a true)).trans_eq (add_halves _)

theorem competitors_bounded : BddAbove competitors := by
  refine ⟨1,?_⟩
  rintro s ⟨r,n,p,h,v⟩
  by_contra! bad
  have e := level_inv h.grows (nodes_mem.mp h.depth)
  rw [h.root,inv_one] at e
  apply v.not_ge
  apply le_trans _ e
  apply sum_le_sum
  intro i hi
  have u := h.grows.mono (mem_cut.mp hi).2
  rw [h.root] at u
  have a := rpow_le_rpow_of_exponent_le (x:=8 * p i) (by linarith)
    (neg_le_neg bad.le)
  rw [rpow_neg_one] at a
  apply a.trans
  rw [←one_div,←one_div]
  exact one_div_le_one_div_of_le (h.grows.pos i) (by linarith)

theorem finite_gap (H : Growth p) (X : LocalTests p) (G : Current p μ d lo hi)
    (finite : finiteRates p) : d < blockExponent := by
  obtain ⟨r,n,q,a,s,u,v⟩ := larger_block H X G finite (by norm_num : (0:ℝ)<8) zero_lt_one
  exact lt_of_lt_of_le u (le_csSup competitors_bounded ⟨r,n,q,a,v⟩)

theorem eigenvalue_gap {α : Type} [Fintype α] (L : Presentation α p)
    (H : Growth p) (X : LocalTests p) (hd : 0 < d)
    (h : α → ℝ) (positive : ∀ a, 0 < h a) (E : L.Eigen d h) :
    d < blockExponent := by
  obtain ⟨_,_,_,G⟩ := L.current H hd h positive E
  exact finite_gap H X G L.finite

#print axioms competitors_bounded
#print axioms finite_gap
#print axioms eigenvalue_gap
end
end Ties
