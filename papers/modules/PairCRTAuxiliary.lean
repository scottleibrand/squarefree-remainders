import PairCRTGraph
import PairCRTStatement

/-! Blend the congruence graph with the two auxiliary quadratic
characters. Evaluating at natural representatives suffices here. -/
namespace PairCRT
open PairSieve
noncomputable section

def symbol (p : ℕ) [Fact p.Prime] (t : ℤ) : Kernel p :=
  fun v j => (↑(quadraticChar (ZMod p) (j*v^2 + t)) : ℂ)

theorem symbol_nat {p : ℕ} [hp : Fact p.Prime] (t : ℤ) (v j : ℕ) :
    symbol p t v j = (quad p ((j:ℤ)*v^2+t) : ℂ) := by
  simp only [symbol, quad, dite_eq_left hp.out, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Complex.ofReal_intCast]

theorem symbol_estimate (law : PairLocal.auxBound) {h p : ℕ} {t : ℤ} [Fact p.Prime]
    (aux : Aux h p t) (ψ : AddChar (ZMod p) ℂ) (inj : Function.Injective ψ) (c d : ℕ) :
    ‖transform (symbol p t) ψ c d‖ ≤ 3*p :=
  law aux.2.1 ψ (primitive inj) _ _ _ (mod_ne aux.2.2.2)

theorem blended {h p q : ℕ} [NeZero h] [Fact p.Prime] [Fact q.Prime]
    (t : ℤ) (c d : ZMod (h*p*q)) :
    completed h p q t c d =
      transform (blend (blend (graph h t) (symbol p t)) (symbol q t)) ZMod.stdAddChar
        c.val d.val := by
  unfold completed transform
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro j _
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  congr 1
  have eq (a b : ℕ) :
      blend (blend (graph h t) (symbol p t)) (symbol q t) a b =
      (term h p q t a b : ℂ) := by
    rw [blend_cast, blend_cast, graph_nat, symbol_nat, symbol_nat]
    by_cases w : weight h t a b <;> simp [term, w]
  simpa using (eq v.val j.val).symm

#print axioms PairCRT.blended
end
end PairCRT
