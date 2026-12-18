import Basic
namespace Sieve.Coverage
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
open Finset

theorem short_gap {d q : ℕ} (hd : 0 < d) (lt : d < 16)
    (hq : 3 ≤ q) (h : q*q ∣ 2^d-1) : q=3 ∧ 6 ≤ d := by
  have sm : 2^d ≤ (2:ℕ)^15 := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 1 < (2:ℕ)^d := Nat.one_lt_pow hd.ne' (by decide)
  have le := Nat.le_of_dvd (by omega : 0 < (2:ℕ)^d-1) h
  have b : q < 182 := by
    by_contra! a
    have hq2 := Nat.mul_le_mul a a
    norm_num at sm hq2
    omega
  have check : ∀ i : Fin 16, ∀ j : Fin 182, 0 < i.val → 3 ≤ j.val →
      j.val*j.val ∣ 2^i.val-1 → j.val=3 ∧ 6 ≤ i.val := by decide +kernel
  exact check ⟨d,lt⟩ ⟨q,b⟩ hd hq h

theorem repeated {n a b q : ℕ} (hp : Nat.Prime q) (h3 : 3 ≤ q)
    (lt : a < b) (gap : b-a < 16) (hn : 2^b < n)
    (ha : q*q ∣ n-2^a) (hb : q*q ∣ n-2^b) : q=3 ∧ a+6 ≤ b := by
  have diff : q*q ∣ 2^a*(2^(b-a)-1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_of_le lt.le, mul_one]
    have h := Nat.dvd_sub ha hb
    have la := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lt.le
    rwa [show n-2^a-(n-2^b)=2^b-2^a by omega] at h
  have co := ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_left 2
  rw [pow_two] at co
  obtain ⟨h,g⟩ := short_gap (by omega : 0 < b-a) gap h3 ((co.pow_right a).dvd_of_dvd_mul_left diff)
  exact ⟨h,by omega⟩

/-- If all positive shifts fail, omitting 3 and a set of other primes can cost
at most one mark per omitted prime beyond three and one per six-slot block for 3. -/
theorem filter_bound {K n : ℕ} (hK : K ≤ 16) (hn : 2^K < n)
    (w : Fin K → ℕ) (hp : ∀ i, Nat.Prime (w i))
    (h3 : ∀ i, 3 ≤ w i) (hit : ∀ i, w i*w i ∣ n-2^(i.val+1))
    (skip : Finset ℕ) (marks : Finset (Fin K))
    (cover : ∀ i, w i ≠ 3 → w i ∉ skip → i ∈ marks) :
    K ≤ marks.card + skip.card + (K+5)/6 := by
  let threes := univ.filter (fun i => w i = 3)
  let omitted := univ.filter (fun i => w i ≠ 3 ∧ w i ∈ skip)
  have repHit {i j : Fin K} (lt : i.val < j.val) (eq : w i = w j) :
      w i = 3 ∧ i.val+1+6 ≤ j.val+1 := by
    have bj := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j.val+1 ≤ K from j.isLt)
    exact repeated (hp i) (h3 i) (by omega) (by omega) (lt_of_le_of_lt bj hn) (hit i) (by rw [eq];exact hit j)
  have bound3 : threes.card ≤ (K+5)/6 := by
    have bd : threes.card ≤ (range ((K+5)/6)).card := by
      apply card_le_card_of_injOn (fun i => i.val/6)
      · intro i _
        exact mem_range.mpr (by change i.val / 6 < (K+5)/6; have := i.isLt; omega)
      intro i hi j hj eq
      have h : w i = w j := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
      change i.val/6=j.val/6 at eq
      rcases lt_trichotomy i.val j.val with l | e | g
      · have := (repHit l h).2
        omega
      · exact Fin.ext e
      · have := (repHit g h.symm).2
        omega
    simpa using bd
  have boundO : omitted.card ≤ skip.card := by
    apply card_le_card_of_injOn w
    · intro i hi
      exact (mem_filter.mp hi).2.2
    intro i hi j hj eq
    rcases lt_trichotomy i.val j.val with l | e | g
    · exact ((mem_filter.mp hi).2.1 (repHit l eq).1).elim
    · exact Fin.ext e
    · exact ((mem_filter.mp hj).2.1 (repHit g eq.symm).1).elim
  have sub : (univ : Finset (Fin K)) ⊆ marks ∪ omitted ∪ threes := by
    intro i _
    by_cases h : w i = 3
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
    by_cases v : w i ∈ skip
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h,v⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (cover i h v))))
  have d := card_le_card sub
  rw [card_univ,Fintype.card_fin] at d
  have e := card_union_le (marks ∪ omitted) threes
  have f := card_union_le marks omitted
  omega

theorem four_cases (p : ℕ → ℕ) (x y : ℕ) :
    p 2 > x ∨ (p 2 ≤ x ∧ p 4 > y) ∨ (p 2 ≤ x ∧ p 4 ≤ y) := by omega
end Sieve.Coverage
#print axioms Sieve.Coverage.filter_bound
