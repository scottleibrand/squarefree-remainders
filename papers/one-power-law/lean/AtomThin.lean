import AtomLift

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A uniform relative-loss estimate at the left endpoint.
It holds for every number of summands. -/

def shrinks (D B T k n : ℕ) :=
  0 < model D T k n ∧ 2 * model B T k n ≤ model D T k n

lemma half_fiber (le : D ≤ B) (dp : 0 < D) (per : cycle B T)
    (eq : M = ∏ q ∈ primes B \ primes D, q^2) (g : ℕ → ℕ)
    (coarse : ∀ i, g i ≡ a [MOD modulus D]) (right : ∀ i, g i ≡ i [MOD M]) (k : ℕ) :
    ∑ i ∈ range M, flag (shrinks D B T k (g i)) ≤ (M:ℝ)*(2/(D:ℝ)) := by
  let v := model D T k a
  have same (i) : model D T k (g i) = v := Representation.periodic (coarse i) T k
  by_cases vp : 0 < v
  · have one (i) :
        flag (shrinks D B T k (g i)) * v ≤ 2*(v - model B T k (g i)) := by
      rw [shrinks,same]
      by_cases h : 2 * model B T k (g i) ≤ v
      · rw [yes (And.intro vp h),one_mul];linarith
      rw [no (show ¬ (0 < v ∧ 2 * model B T k (g i) ≤ v) from fun t => h t.2),zero_mul]
      have t := monotone_model per (enlarge per le) le k (g i)
      rw [same] at t
      linarith
    apply le_of_mul_le_mul_right _ vp
    rw [sum_mul]
    refine (sum_le_sum fun i _ => one i).trans ?_
    rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,lift_mean le eq g coarse right]
    change 2 * ((M:ℝ)*v - (M:ℝ)*(_*v)) ≤ _
    have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lift_floor B dp) vp.le)
      (Nat.cast_nonneg (α:=ℝ) M)
    rw [show (2:ℝ)/D = 2*(1/(D:ℝ)) by ring]
    linarith only [u]
  simp only [shrinks,same,vp,false_and,no (show ¬ False from id),sum_const_zero]
  positivity

theorem half_circle (le : D ≤ B) (dp : 0 < D) (per : cycle B T) (k : ℕ) :
    circle (modulus B) (shrinks D B T k) ≤ 2/(D:ℝ) := by
  let M := ∏ q ∈ primes B \ primes D, q^2
  have mp : 0 < M := prod_pos fun _ h => pow_pos (prime_mem.mp (mem_sdiff.mp h).1).1.1.pos _
  have co : M.Coprime (modulus D) := (Nat.Coprime.of_dvd_left (dvd_mul_left _ 2) (diff_coprime D B)).symm
  have sub : primes D ⊆ primes B := fun _ h =>
    prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans le⟩
  have eq : modulus B = M*modulus D := (prod_sdiff sub).symm
  have lp := modulus_pos B
  rw [circle,div_le_iff₀ (by positivity),eq,crt_range mp (modulus_pos D) co]
  have h (a : ℕ) :
      ∑ i ∈ range M, flag (shrinks D B T k (Nat.chineseRemainder co i a).val) ≤
        (M:ℝ)*(2/(D:ℝ)) :=
    half_fiber le dp per rfl (fun i => (Nat.chineseRemainder co i a).val)
      (a:=a) (fun i => (Nat.chineseRemainder co i a).property.2)
      (fun i => (Nat.chineseRemainder co i a).property.1) k
  refine (sum_le_sum fun a _ => h a).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end LocalLaw
