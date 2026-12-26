import PairLfunRecurrence
import PairLfunCut
import PairCubicPower

/-! From a point-count estimate on the even extensions to the
uniform three-square-root bound on the ground field. The constant
in the extension estimate may depend arbitrarily on the input. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P Q : (ZMod p)[X]} {n d : ℕ}
variable {ψ : AddChar (ZMod p) ℂ} {c b : ZMod p}

lemma traceSum_one (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    traceSum ψ c b 1 = PairLocal.phase ψ c b := by
  let _ : Fintype (GaloisField p 1) := Fintype.ofFinite _
  let e := (GaloisField.equivZmodP p).symm
  have em (x : ZMod p) : e x = algebraMap (ZMod p) (GaloisField p 1) x :=
    e.commutes x
  change sumOver (GaloisField p 1) ψ c b = _
  symm
  unfold PairLocal.phase sumOver
  refine sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_erase.mpr ⟨(map_ne_zero_iff e e.injective).mpr (mem_erase.mp hx).1,mem_univ _⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,mem_erase.mpr ⟨(map_ne_zero_iff e e.injective).mp
      (mem_erase.mp hy).1,mem_univ _⟩,rfl⟩
  intro x _
  rw [em,← map_inv₀,← map_pow,← map_mul,← map_mul,← map_add,Algebra.trace_algebraMap,
    GaloisField.finrank p (by decide : 1 ≠ 0),one_smul]

theorem result (h : eventual) : PairLocal.weil := by
  intro p fact odd ψ pr c b cn bn
  rw [← traceSum_one]
  exact bound_of_recurrence (by omega : 0 < p) (coeffL_zero ψ c b)
    (coeffL_cut pr cn b) (fun n _ => recurrence ψ c b n) (h odd ψ pr c b cn bn)

#print axioms result
end
end PairLfun
