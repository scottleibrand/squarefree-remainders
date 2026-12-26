import PairLfunStatement
import PairLfunMonics
import PairLfunMarker

/-! A multiplicative weight on monics. Vanishing at polynomials
divisible by X removes x=0 from the finite-field sum automatically. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P Q : (ZMod p)[X]} {n d : ℕ}
variable {ψ : AddChar (ZMod p) ℂ} {c b : ZMod p}

def weight (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) (P : (ZMod p)[X]) :=
  if P.coeff 0 = 0 then (0 : ℂ) else ψ (score c b P)

def coeffL (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) (n : ℕ) :=
  ∑ P ∈ monics (ZMod p) n, weight ψ c b P

lemma weight_one (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    weight ψ c b 1 = 1 := by simp [weight,score_one]

lemma coeffL_zero (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    coeffL ψ c b 0 = 1 := by rw [coeffL,monics_zero,sum_singleton,weight_one]

lemma weight_mul (mp : P.Monic) (mq : Q.Monic) (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    weight ψ c b (P*Q) = weight ψ c b P * weight ψ c b Q := by
  by_cases p0 : P.coeff 0 = 0
  · simp [weight,p0]
  by_cases q0 : Q.coeff 0 = 0
  · simp [weight,q0]
  simp only [weight,mul_coeff_zero,mul_ne_zero p0 q0,p0,q0,ite_false,
    score_mul mp mq p0 q0,AddChar.map_add_eq_mul]

lemma divisible_sum (mp : P.Monic) (deg : P.natDegree = d) (le : d ≤ n)
    (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    (∑ Q ∈ monics (ZMod p) n with P ∣ Q, weight ψ c b Q) =
      weight ψ c b P * coeffL ψ c b (n-d) := by
  rw [divisible_image mp deg le,sum_image,coeffL,mul_sum]
  · exact sum_congr rfl (fun Q hq => weight_mul mp (mem_monics.mp hq).1 ψ c b)
  exact fun _ _ _ _ e => mul_left_cancel₀ mp.ne_zero e

lemma mark_sum (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    (∑ x : K, weight ψ c b (mark (ZMod p) x)) = sumOver K ψ c b := by
  rw [← sum_erase_add univ _ (mem_univ (0:K)),sumOver]
  have e : weight ψ c b (mark (ZMod p) (0:K)) = 0 := by
    rw [weight,mark_zero,ite_eq_left rfl]
  rw [e,add_zero]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨nz,eq⟩ := score_mark c b (mem_erase.mp hx).1
  rw [weight,ite_eq_right nz,eq]

#print axioms mark_sum
#print axioms divisible_sum
end
end PairLfun
