import AtomBinMean

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

theorem finite_bins (le : D ≤ B) (zn : 0 ≤ z) :
    histogram B z ≤ binUpper D z := by
  let M := ∏ q ∈ primes B \ primes D, q^2
  have mp : 0 < M := prod_pos fun _ h => pow_pos (prime_mem.mp (mem_sdiff.mp h).1).1.1.pos _
  have co : M.Coprime (modulus D) := (Nat.Coprime.of_dvd_left (dvd_mul_left _ 2) (diff_coprime D B)).symm
  have sub : primes D ⊆ primes B := fun _ h =>
    prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans le⟩
  have eq : modulus B = M*modulus D := (prod_sdiff sub).symm
  have lp := modulus_pos D
  have h (a : ℕ) := bin_fiber le zn rfl
    (fun i => (Nat.chineseRemainder co i a).val) (a:=a)
    (fun i => (Nat.chineseRemainder co i a).property.2)
    (fun i => (Nat.chineseRemainder co i a).property.1)
  have eq' : sieveMod D = modulus D := by rw [sieveMod,sieve_eq,Representation.modulus]
  rw [hist_eq,circle,eq,crt_range mp lp co,binUpper,eq']
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity))
      (by norm_num)).trans_eq ?_
  rw [← mul_sum,Nat.cast_mul]
  field_simp
  exact mul_comm ..

theorem bin_answer : binClaim := by
  intro D z zn
  refine ⟨hist_below D z,le_of_tendsto (hist_limit z) ?_⟩
  filter_upwards [eventually_ge_atTop D] with B le
  exact finite_bins le zn

end
end LocalLaw
