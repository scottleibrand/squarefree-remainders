import PairLfunLevels
import PairLfunWeight

/-! Double-count marked monics. Fixing the polynomial gives n
markers; fixing the point of degree d gives an arbitrary monic
quotient of degree n−d and a trace character. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P Q : (ZMod p)[X]} {n d : ℕ}
variable {ψ : AddChar (ZMod p) ℂ} {c b : ZMod p}
open Module

lemma marks_cost (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (P : (ZMod p)[X]) (u : ℂ) :
    ((marks K P).card : ℂ)*u =
      ∑ x : K, if mark (ZMod p) x ∣ P then u else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma sum_extension (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p)
    (dg : finrank (ZMod p) K = d) (le : d ≤ n) :
    ∑ P ∈ monics (ZMod p) n, ((marks K P).card : ℂ) * weight ψ c b P =
      sumOver K ψ c b * coeffL ψ c b (n-d) := by
  simp_rw [marks_cost]
  rw [sum_comm,← mark_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  exact divisible_sum (mark_monic _ x) ((mark_degree _ x).trans dg) le ψ c b

lemma sum_level (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) (dp : 0 < d) (le : d ≤ n) :
    ∑ P ∈ monics (ZMod p) n, (level P d : ℂ)*weight ψ c b P =
      traceSum ψ c b d * coeffL ψ c b (n-d) := by
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
  exact sum_extension (GaloisField p d) ψ c b (GaloisField.finrank p dp.ne') le

theorem recurrence (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) (n : ℕ) :
    (n:ℂ) * coeffL ψ c b n =
      ∑ d ∈ Icc 1 n, traceSum ψ c b d * coeffL ψ c b (n-d) := by
  calc
    _ = ∑ P ∈ monics (ZMod p) n, ∑ d ∈ Icc 1 n, (level P d : ℂ)*weight ψ c b P := by
      rw [coeffL,mul_sum]
      refine sum_congr rfl fun P hp => ?_
      obtain ⟨mp,deg⟩ := mem_monics.mp hp
      rw [← sum_mul,← Nat.cast_sum,marker_total mp deg.le,deg]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun d hd => sum_level ψ c b (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

#print axioms recurrence
end
end PairLfun
