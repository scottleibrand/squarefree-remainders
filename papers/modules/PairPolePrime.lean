import PairPoleShape
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! For every prime larger than the interval, evaluate at a pole of
multiplicity one. Exactly one summand survives, with unit coefficient. -/
namespace PairEnergy
open Finset Polynomial

theorem P_nonzero {n : Quad} {v Z : ℕ} (pr : Nat.Prime v) (large : 2*Z < v)
    (box : n ∈ quads (Icc 1 (2*Z))) (goodn : good n) :
    (P n).map (Int.castRingHom (ZMod v)) ≠ 0 := by
  let : Fact v.Prime := ⟨pr⟩
  have sep {a b : ℕ} (ha : a < v) (hb : b < v) (neq : a ≠ b) :
      (a:ZMod v)-b ≠ 0 :=
    sub_ne_zero.mpr fun eq =>
      neq (((ZMod.natCast_eq_natCast_iff a b v).mp eq).eq_of_lt_of_lt ha hb)
  have nonzero (F : ℤ[X]) (a : ℕ) (nz : aeval (a:ZMod v) F ≠ 0) :
      F.map (Int.castRingHom (ZMod v)) ≠ 0 := by
    intro eq
    apply nz
    rw [aeval_def, ← eval_map]
    change eval _ (F.map (Int.castRingHom (ZMod v))) = _
    rw [eq, eval_zero]
  refine by_shape goodn (fun a => a < v) (fun F => F.map (Int.castRingHom (ZMod v)) ≠ 0)
    ?_ ?_ ?_ ?_
  · simp only [quads, mem_product, mem_Icc] at box
    intro a ha
    simp only [entries, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact box.1.1.2.trans_lt large
    · exact box.1.2.2.trans_lt large
    · exact box.2.1.2.trans_lt large
    · exact box.2.2.2.trans_lt large
  · intro a b ha hb ab
    apply nonzero _ a
    simp [Q2, pole, sep hb ha ab.symm]
  · intro a b c ha hb hc ab _ bc
    apply nonzero _ b
    simp [Q3, pole, sep ha hb ab, sep hc hb bc.symm]
  · intro a b c d ha hb hc hd ab ac ad _ _ _
    apply nonzero _ a
    simp [Q4, pole, sep hb ha ab.symm, sep hc ha ac.symm, sep hd ha ad.symm]

#print axioms PairEnergy.P_nonzero
end PairEnergy
