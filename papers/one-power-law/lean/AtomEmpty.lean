import AtomDiffuse

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The probability of seeing no active prime is a finite product. -/

def idle (S : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ S, n % p^2 ∉ labels allIdx p

lemma idle_one (h : idle (primes B) n) (tp : 0 < T) :
    score B T allIdx n = 1 := by
  have ok (i) : passesAt (primes B) allIdx n i := by
    refine ⟨trivial,?_⟩
    intro p hp eq
    exact h p hp (eq ▸ (label_mem (prime_mem.mp hp).1 (all_agree p) i).mpr trivial)
  rw [score,portion]
  simp only [yes (ok _),sum_const,card_range,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

lemma idle_step (hp : p ∈ primes B) (sel : S ⊆ primes B) (out : p ∉ S) :
    (∑ n ∈ range (modulus B), flag (idle (insert p S) n)) =
      (1-weight p) * ∑ n ∈ range (modulus B), flag (idle S n) := by
  let f := fun n => flag (idle (insert p S) n)
  let g := fun n => (1-weight p)*flag (idle S n)
  have ap := (prime_mem.mp hp).1
  have eq (u : ℕ → ℕ) (sl : slice B p u) :
      ∑ i ∈ range (p^2), f (u i) = ∑ i ∈ range (p^2), g (u i) := by
    have fixed (i : ℕ) : idle S (u i) ↔ idle S (u 0) := by
      unfold idle
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      rw [show (u i)%q^2 = (u 0)%q^2 from sl.2 q (sel hq) (by rintro rfl;contradiction) i]
    have step (i) : f (u i)-g (u i) = noise (labels allIdx) p (u i) * flag (idle S (u 0)) := by
      have e : idle (insert p S) (u i) ↔
          ((u i)%p^2 ∉ labels allIdx p) ∧ idle S (u i) := by simp [idle]
      unfold f g noise
      rw [e,flag_and,fixed,weight_eq ap]
      by_cases mem : (u i)%p^2 ∈ labels allIdx p <;> by_cases ok : idle S (u 0) <;> simp [mem,ok,flag]
    rw [← sub_eq_zero,← sum_sub_distrib]
    simp_rw [step]
    rw [← sum_mul,zero_slice sl (label_sub ap _) ap.1.pos,zero_mul]
  rw [mul_sum]
  exact le_antisymm (by_slice hp f g (fun u sl => (eq u sl).le))
    (by_slice hp g f (fun u sl => (eq u sl).ge))

theorem idle_product (sel : S ⊆ primes B) :
    (∑ n ∈ range (modulus B), flag (idle S n)) =
      (∏ p ∈ S, (1-weight p)) * (modulus B:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [idle, flag]
  | insert p S out ih =>
    have sub := (subset_insert p S).trans sel
    rw [idle_step (sel (mem_insert_self ..)) sub out,prod_insert out,ih sub,mul_assoc]

lemma weight_lt (ap : Allowed p) : weight p < 1 := by
  have dv : period p ∣ p*(p-1) := by
    change Orders.ord (p^2) ∣ _
    apply Orders.ord_iff.mpr
    simpa [Nat.totient_prime_pow ap.1 (by decide : 0 < 2)] using
      Nat.ModEq.pow_totient ((coprime_two ap).pow_right 2)
  have pp := ap.1.pos
  have low := ap.2
  rw [weight_eq ap,prob,all_size ap,div_lt_one (by positivity)]
  have v : period p < p^2 := (Nat.le_of_dvd
    (Nat.mul_pos pp (by omega : 0 < p-1)) dv).trans_lt
      (by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) pp)
  exact_mod_cast v

end
end LocalLaw
