import RepresentationConstant

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Conditional expectations under a refinement of the finite sieve. -/

def factor (S : Finset ℕ) := ∏ p ∈ S, (1-1/(p:ℝ)^2)

lemma split_expected (l : D ≤ B) :
    expected B = factor (primes B \ primes D) * expected D := by
  have sub : primes D ⊆ primes B := fun _ h =>
    prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans l⟩
  exact (prod_sdiff sub).symm

lemma expected_pos (B : ℕ) : 0 < expected B := by
  apply prod_pos
  intro p hp
  have b : (1:ℝ) < p := by exact_mod_cast (show 1 < p from (prime_mem.mp hp).1.1.one_lt)
  rw [sub_pos,div_lt_one (by positivity)]
  exact one_lt_pow₀ b (by decide)

lemma diff_coprime (D B : ℕ) :
    (2*modulus D).Coprime (∏ p ∈ primes B \ primes D, p^2) := by
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨hb,out⟩ := mem_sdiff.mp hp
  have ap := (prime_mem.mp hb).1
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.mul_left (coprime_two ap)
  apply Nat.Coprime.prod_left
  intro q hq
  apply Nat.Coprime.pow_left
  exact (Nat.coprime_primes (prime_mem.mp hq).1.1 ap.1).mpr
    (fun e => out (e ▸ hq))

lemma safe_split (l : D ≤ B) (n x u : ℕ) (hx : n ≡ x [MOD modulus D])
    (hu : n ≡ u [MOD ∏ p ∈ primes B \ primes D, p^2]) (w : List ℕ) :
    safe B n w ↔ safe D x w ∧ (∀ p ∈ primes B \ primes D, ¬ u ≡ shift w [MOD p^2]) := by
  constructor
  · intro s
    refine ⟨fun p hp h2 lt e => s _ hp h2 (lt.trans l)
      (e.trans ((Nat.ModEq.of_dvd (divides ⟨hp,h2⟩ lt) hx).symm)),?_⟩
    intro p hp e
    obtain ⟨a,b⟩ := prime_mem.mp (mem_sdiff.mp hp).1
    exact s _ a.1 a.2 b ((Nat.ModEq.of_dvd
      (dvd_prod_of_mem (fun q : ℕ => q^2) hp) hu).trans e).symm
  rintro ⟨d,t⟩ p pr op le e
  by_cases lo : p ≤ D
  · exact d p pr op lo (e.trans (Nat.ModEq.of_dvd (divides ⟨pr,op⟩ lo) hx))
  have hp : p ∈ primes B \ primes D := mem_sdiff.mpr
    ⟨prime_mem.mpr ⟨⟨pr,op⟩,le⟩,fun j => lo (prime_mem.mp j).2⟩
  exact t p hp ((Nat.ModEq.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp) hu).symm.trans e.symm)

lemma rest_volume {M : ℕ} [NeZero M] (h : ∀ p ∈ S, Nat.Prime p)
    (eq : M = ∏ q ∈ S, q^2) (n : ℕ) : volume M S n = (M:ℝ)*factor S := by
  rw [product_count S n h M eq]
  rw [eq,Nat.cast_prod,factor,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have := (h _ hp).pos
  rw [Nat.cast_pow]
  field_simp

end
end Representation
