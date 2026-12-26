import SwapBinary
import LayerLocal

/-! Finite sieve, uniform over every threshold and translate. The local
density calculation and the Euler product are from the earlier odd law. -/
namespace BinaryLayer
open Finset SwapCounts
open scoped Classical
noncomputable section

def test (B n : ℕ) (s : Finset ℕ) :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ B → ¬ value s ≡ n [MOD p^2]
def screened (B H k n : ℕ) := (viable H k n).filter (test B n)
def good (H k n : ℕ) := (viable H k n).filter fun s => Squarefree (n-value s)
def omitted (B H k n : ℕ) := screened B H k n \ good H k n

lemma test_cycle (B n : ℕ) (s : Finset ℕ) :
    DigitLocal.within (DigitLocal.primes B) n (value s : ZMod (DigitLocal.modulus B)) ↔
      test B n s := by
  rw [DigitLocal.within_cast (fun _ hp =>
    DigitLocal.divides (DigitLocal.prime_mem.mp hp).1 (DigitLocal.prime_mem.mp hp).2)]
  exact ⟨fun h _ pr odd le => h _ (DigitLocal.prime_mem.mpr ⟨⟨pr,odd⟩,le⟩),
    fun h _ hp => h _ (DigitLocal.prime_mem.mp hp).1.1
      (DigitLocal.prime_mem.mp hp).1.2 (DigitLocal.prime_mem.mp hp).2⟩

theorem finite_sieve (B : ℕ) {η : ℝ} (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ H k n : ℕ, K ≤ k → k+K ≤ H →
      |((screened B H k n).card:ℝ) - (viable H k n).card * DigitLocal.expected B| ≤
        η * H.choose k := by
  let M := DigitLocal.modulus B
  obtain ⟨K,kp,bound⟩ := modular (Nat.totient_pos.mpr (DigitLocal.modulus_pos B))
    (Nat.ModEq.pow_totient (DigitLocal.modulus_odd B)) ep
  refine ⟨K,kp,?_⟩
  intro H k n lo hi
  let P := fun z : ZMod M => DigitLocal.within (DigitLocal.primes B) n z
  have eq : (viable H k n).filter (fun s => P (value s)) = screened B H k n := by
    ext s
    rw [screened,mem_filter,mem_filter]
    exact and_congr_right (fun _ => test_cycle B n s)
  have avg : average P = DigitLocal.expected B := DigitLocal.expectation B n
  have main := bound H k n lo hi P
  rwa [eq,avg] at main

lemma sub_screened (B H k n : ℕ) : good H k n ⊆ screened B H k n := by
  intro s hs
  obtain ⟨v,h⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨v,fun p pr _ _ eq => ?_⟩
  apply Nat.squarefree_iff_prime_squarefree.mp h p pr
  rw [← sq]
  exact (Nat.modEq_iff_dvd' (mem_filter.mp v).2.le).mp eq

lemma even_value (s : Finset ℕ) {H : ℕ} (sub : s ⊆ slots H) : Even (value s) := by
  rw [even_iff_two_dvd]
  exact dvd_sum fun e he => dvd_pow_self _ (slots_mem.mp (sub he)).1.ne'

lemma missed {B H k n : ℕ} {s : Finset ℕ} (odd : Odd n) (h : s ∈ omitted B H k n) :
    ∃ p > B, p.Prime ∧ p^2 ≤ n ∧ value s ≡ n [MOD p^2] := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨v,t⟩ := mem_filter.mp a
  obtain ⟨u,lt⟩ := mem_filter.mp v
  have bad : ¬ Squarefree (n-value s) := fun g => b (mem_filter.mpr ⟨v,g⟩)
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,pr,dv⟩ := bad
  have gt : 2 < p := by
    by_contra! le
    have d := (dvd_mul_right p p).trans dv
    rw [le_antisymm le pr.two_le] at d
    have := Nat.odd_iff.mp (Nat.Odd.sub_even lt.le odd (even_value s (layer_mem.mp u).1))
    omega
  rw [← sq] at dv
  have e := (Nat.modEq_iff_dvd' lt.le).mpr dv
  exact ⟨p,lt_of_not_ge (fun le => t _ pr gt le e),pr,
    (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv).trans (Nat.sub_le ..),e⟩

#print axioms finite_sieve
#print axioms missed
end
end BinaryLayer
