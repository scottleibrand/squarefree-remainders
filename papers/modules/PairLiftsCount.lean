import Mathlib.Algebra.Field.ZMod
import PairLiftsPoint

/-! A degree bound controls all reductions mod v. The second digit
is free in the crude count, unique for simple roots. -/
namespace PairLifts
open Finset Polynomial

variable {F : ℤ[X]} {v : ℕ}

theorem reductions (deg : F.natDegree ≤ 6) (pr : v.Prime)
    (nz : F.map (Int.castRingHom (ZMod v)) ≠ 0) :
    ((roots F v).image (fun a : ℕ => (a:ZMod v))).card ≤ 6 := by
  have : Fact v.Prime := ⟨pr⟩
  apply le_trans _ (natDegree_map_le.trans deg :
    (F.map (Int.castRingHom (ZMod v))).natDegree ≤ 6)
  apply Polynomial.card_le_degree_of_subset_roots
  intro r hr
  rw [Finset.mem_val] at hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  exact (Polynomial.mem_roots nz).mpr (root_mod ha)

theorem all (deg : F.natDegree ≤ 6) (pr : v.Prime)
    (nz : F.map (Int.castRingHom (ZMod v)) ≠ 0) : (roots F v).card ≤ 6*v := by
  let R := (roots F v).image (fun a : ℕ => (a:ZMod v))
  have c : (R ×ˢ range v).card ≤ 6*v := by
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (reductions deg pr nz)
  apply le_trans _ c
  apply card_le_card_of_injOn (fun a : ℕ => ((a:ZMod v), a / v))
  · intro a ha
    apply mem_product.mpr
    refine ⟨mem_image_of_mem _ ha,mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul pr.pos]
    simpa only [sq] using (mem_roots_iff.mp ha).1
  · intro a _ b _ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have e₃ := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e₁
    simpa only [Nat.mod_add_div] using
      (congrArg₂ (· + ·) e₃ (congrArg (v * ·) e₂))

theorem simple (deg : F.natDegree ≤ 6) (pr : v.Prime)
    (nz : F.map (Int.castRingHom (ZMod v)) ≠ 0) :
    ((roots F v).filter (fun a : ℕ => ¬(v:ℤ) ∣ F.derivative.eval (a:ℤ))).card ≤ 6 := by
  apply le_trans _ (reductions deg pr nz)
  apply card_le_card_of_injOn (fun a : ℕ => (a:ZMod v))
  · intro a ha
    exact mem_image_of_mem _ (mem_filter.mp ha).1
  · intro a ha b hb e
    exact lift_unique pr (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp ha).2 e

#print axioms all
#print axioms simple
end PairLifts
