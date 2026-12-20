import AtomResidueCount

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A perfect input above 2^(B²) avoids all active residues
through B. Conversely, losing a power requires a divisor square
no bigger than the input. -/

def clean (B : ℕ) := oddSet (idle (primes B))

lemma idle_rep (B : ℕ) : repeatsAt (modulus B) (idle (primes B)) := by
  intro a b eq
  unfold idle
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  rw [show a%p^2 = b%p^2 from Nat.ModEq.of_dvd
    (divides (prime_mem.mp h).1 (prime_mem.mp h).2) eq]

lemma clean_rate (B : ℕ) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |Branch.freq X (clean B) - allProduct B| ≤ ε := by
  have mo := Nat.coprime_two_left.mp (modulus_odd B)
  have h := odd_error mo (idle_rep B) ep
  have eq : circle (modulus B) (idle (primes B)) / 2 = allProduct B := by
    rw [circle,idle_product (Subset.rfl : primes B ⊆ primes B),all_form]
    have mp := modulus_pos B
    rw [mul_div_cancel_right₀ _ (by positivity)]
  rwa [eq] at h

lemma legal_all (odd : Odd n) (pos : 0 < i) (le : i ≤ Nat.log 2 n) : 2^i < n := by
  have low := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (Nat.pow_log_le_self 2 odd.pos.ne')
  refine low.lt_of_ne ?_
  rintro rfl
  exact (Nat.not_odd_iff_even.mpr (even_two.pow_of_ne_zero pos.ne')) odd

lemma perfect_clean (ok : perfect n) (large : 2^(B^2) < n) : clean B n := by
  obtain ⟨_,o,good⟩ := ok
  refine ⟨o,?_⟩
  intro p hp hit
  obtain ⟨ap,le⟩ := prime_mem.mp hp
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  have d : period p ≤ p^2 := by
    have l := size_mono (label_sub ap allIdx)
    rw [all_size ap,size,card_range] at l
    exact_mod_cast l
  have bound : 1+i ≤ B^2 := by
    rw [add_comm]
    exact (mem_range.mp (mem_filter.mp hi).1).trans_le
      (d.trans (Nat.pow_le_pow_left le 2))
  have lt := (Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans_lt large
  have h := (Nat.modEq_iff_dvd' lt.le).mp (show 2^(1+i) ≡ n [MOD p^2] from eq)
  rw [sq] at h
  exact Nat.squarefree_iff_prime_squarefree.mp (good _ (by omega) lt) p ap.1 h

lemma perfect_up (B X : ℕ) :
    allRate X ≤ Branch.freq X (clean B) + ((2^(B^2):ℕ):ℝ)/X :=
  early_loss (F:=perfect) (fun _ hn =>
    le_of_not_gt (fun gt => (mem_filter.mp hn).2.2 (perfect_clean (mem_filter.mp hn).2.1 gt)))

lemma missing (h : clean B n) (big : 1 < n) (bad : ¬perfect n) :
    ∃ p : ℕ, Allowed p ∧ B < p ∧ p^2 ≤ n ∧ n % p^2 ∈ labels allIdx p := by
  by_contra! no
  refine bad ⟨big,h.1,?_⟩
  intro e pos lt
  by_contra sf
  obtain ⟨p,ap,hit,dv⟩ := primeWitness h.1 pos lt sf
  have mem : n % p^2 ∈ labels allIdx p := by
    have eq : symbol p (e-1) = n%p^2 := by
      rw [symbol,show 1+(e-1) = e by omega];exact hit
    rw [← eq]
    exact (label_mem ap (all_agree p) _).mpr trivial
  have high : B < p := lt_of_not_ge fun le => h.2 p (prime_mem.mpr ⟨ap,le⟩) mem
  exact no p ap high ((Nat.le_of_dvd (by omega : 0 < n-2^e) dv).trans (Nat.sub_le ..)) mem

end
end LocalLaw
