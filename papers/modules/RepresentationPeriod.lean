import RepresentationCompare

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! A genuine periodic function of the input, with a positive
common period for the exponent test. -/

def primes (B : ℕ) := (range (B+1)).filter Allowed
def modulus (B : ℕ) := ∏ q ∈ primes B, q^2

lemma prime_mem : q ∈ primes B ↔ Allowed q ∧ q ≤ B := by
  simp [primes, and_comm]

lemma modulus_pos (B : ℕ) : 0 < modulus B :=
  prod_pos fun _ hq => pow_pos (prime_mem.mp hq).1.1.pos _

lemma modulus_odd (B : ℕ) : Nat.Coprime 2 (modulus B) :=
  Nat.Coprime.prod_right fun _ hq => (coprime_two (prime_mem.mp hq).1).pow_right _

lemma divides (h : Allowed q) (l : q ≤ B) : q^2 ∣ modulus B :=
  dvd_prod_of_mem (fun p : ℕ => p^2) (prime_mem.mpr ⟨h,l⟩)

lemma common_cycle (B : ℕ) : cycle B (modulus B).totient :=
  ⟨Nat.totient_pos.mpr (modulus_pos B),fun _ hq odd l =>
    Nat.ModEq.of_dvd (divides ⟨hq,odd⟩ l) (Nat.ModEq.pow_totient (modulus_odd B))⟩

theorem periodic (h : a ≡ b [MOD modulus B]) (T k : ℕ) :
    model B T k a = model B T k b := by
  have e : safe B a = safe B b := by
    funext w
    apply propext
    constructor
    · exact fun ok q pr odd l he => ok q pr odd l
        (he.trans (Nat.ModEq.of_dvd (divides ⟨pr,odd⟩ l) h.symm))
    exact fun ok q pr odd l he => ok q pr odd l
      (he.trans (Nat.ModEq.of_dvd (divides ⟨pr,odd⟩ l) h))
  unfold model
  simp only [e]

def localTest (B : ℕ) (f : List ℕ → Prop) :=
  ∀ u v : List ℕ, (∀ p, Allowed p → p ≤ B → shift u ≡ shift v [MOD p^2]) → (f u ↔ f v)

lemma is_local (B n : ℕ) : localTest B (safe B n) := by
  intro u v e
  exact ⟨fun ok p hp odd l hit => ok p hp odd l ((e p ⟨hp,odd⟩ l).trans hit),
    fun ok p hp odd l hit => ok p hp odd l ((e p ⟨hp,odd⟩ l).symm.trans hit)⟩

lemma under_cons {f : List ℕ → Prop} (h : localTest B f) (i : ℕ) :
    localTest B (fun w => f (i::w)) := by
  intro u v e
  apply h
  intro p hp l
  rw [shift_cons,shift_cons]
  exact (e p hp l).add_left _

lemma cycles_sum (g : ℕ → ℝ) (per : ∀ a i, g (T*a+i) = g i) (a : ℕ) :
    ∑ i ∈ range (T*a), g i = (a:ℝ) * ∑ i ∈ range T, g i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_congr (s₁:=range T) rfl (g:=g) (fun i _ => per a i),
       Nat.cast_succ,add_mul,one_mul]

lemma shift_cycle (h : cycle B T) (a i : ℕ) (w : List ℕ) (p : ℕ)
    (hp : Allowed p) (l : p ≤ B) :
    shift ((1+(T*a+i))::w) ≡ shift ((1+i)::w) [MOD p^2] := by
  rw [shift_cons,shift_cons,show 1+(T*a+i) = (1+i)+T*a by omega,pow_add,pow_mul]
  apply Nat.ModEq.add_right
  simpa using Nat.ModEq.mul_left ((2:ℕ)^(1+i)) ((h.2 _ hp.1 hp.2 l).pow a)

theorem rescale (h : cycle B T) (a k : ℕ) (f : List ℕ → Prop) (loc : localTest B f) :
    total (T*a) k f = (a:ℝ)^k * total T k f := by
  induction k generalizing f with
  | zero => simp [total,tuples]
  | succ k ih =>
    let g := fun i : ℕ => total T k (fun w => f ((1+i)::w))
    have period (x i : ℕ) : g (T*x+i) = g i := by
      apply sum_congr rfl
      intro w _
      exact congrArg flag (propext (loc _ _ (shift_cycle h x i w)))
    rw [total,total,tuples_sum,tuples_sum]
    trans ∑ i ∈ range (T*a), (a:ℝ)^k * g i
    · apply sum_congr rfl
      intro i _
      exact ih _ (under_cons loc (1+i))
    rw [← mul_sum,cycles_sum g period,pow_succ,mul_assoc]
    rfl

end
end Representation
