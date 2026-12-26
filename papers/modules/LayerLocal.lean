import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree

/-! The odd sieve density. Extracted from the RepresentationPeriod, CRT,
Volume and Euler modules with just the small indicator lemmas they need.
No exceptional-set estimate enters the pointwise theorem. -/
namespace DigitLocal
open Finset Real Filter
open scoped Classical
noncomputable section
variable {q B : ℕ} {S : Finset ℕ}

def Allowed (q : ℕ) : Prop := Nat.Prime q ∧ 2 < q

theorem coprime_two {p : ℕ} (h : Allowed p) : (2:ℕ).Coprime p :=
  (Nat.coprime_primes Nat.prime_two h.1).mpr (ne_of_lt h.2)

def flag (P : Prop) : ℝ := if P then 1 else 0
lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h,flag]
lemma sum_eq_flag {α : Type*} {U : Finset α} {x : α} (hx : x ∈ U) :
    ∑ y ∈ U, flag (x = y) = 1 := by simp [flag,hx]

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

def within (S : Finset ℕ) (n : ℕ) {M : ℕ} (x : ZMod M) :=
  ∀ p ∈ S, ¬ x.val ≡ n [MOD p^2]

def volume (M : ℕ) [NeZero M] (S : Finset ℕ) (n : ℕ) :=
  ∑ x : ZMod M, flag (within S n x)

def expected (B : ℕ) := ∏ p ∈ primes B, (1-1/(p:ℝ)^2)

lemma within_cast {M : ℕ} (covers : ∀ p ∈ S, p^2 ∣ M) (a n : ℕ) :
    within S n (a : ZMod M) ↔ ∀ p ∈ S, ¬ a ≡ n [MOD p^2] := by
  unfold within
  rw [ZMod.val_natCast]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  rw [Nat.ModEq,Nat.ModEq,Nat.mod_mod_of_dvd _ (covers p h)]

lemma mass_one (a : ℕ) [NeZero a] (n : ℕ) :
    ∑ x : ZMod a, flag (x ≠ n) = (a:ℝ)-1 := by
  have h (x : ZMod a) : flag (x ≠ n) = 1 - flag ((n:ZMod a) = x) := by
    by_cases eq : x = (n:ZMod a)
    · simp [eq,flag]
    simp [flag,eq,Ne.symm eq]
  simp_rw [h]
  rw [sum_sub_distrib,sum_eq_flag (mem_univ (n:ZMod a)),sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,mul_one]

lemma crt_step {M p : ℕ} [NeZero M] [NeZero p] (n : ℕ)
    (covers : ∀ q ∈ S, q^2 ∣ M) (cop : (p^2).Coprime M) :
    volume (p^2*M) (insert p S) n = ((p:ℝ)^2-1)*volume M S n := by
  let e := ZMod.chineseRemainder cop
  let f := fun u : ZMod (p^2) × ZMod M => flag (u.1 ≠ n)*flag (within S n u.2)
  have proj (x : ZMod (p^2*M)) :
      flag (within (insert p S) n x) = f (e x) := by
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod (p^2*M)) = x :=
      ⟨x.val,ZMod.natCast_zmod_val x⟩
    have big : ∀ q ∈ insert p S, q^2 ∣ p^2*M := by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact dvd_mul_right ..
      exact dvd_mul_of_dvd_right (covers q h) _
    rw [within_cast big,map_natCast]
    change _ = flag ((a:ZMod (p^2)) ≠ n) * flag (within S n (a : ZMod M))
    rw [within_cast covers,← flag_and,Finset.forall_mem_insert,ne_eq,ZMod.natCast_eq_natCast_iff]
  unfold volume
  simp_rw [proj]
  rw [show ∑ x, f (e x) = ∑ u, f u from e.toEquiv.sum_comp f,Fintype.sum_prod_type]
  simp only [f,← mul_sum,← sum_mul]
  rw [mass_one,Nat.cast_pow]

lemma product_count (S : Finset ℕ) (n : ℕ) (h : ∀ q ∈ S, Nat.Prime q) :
    ∀ (M : ℕ) [NeZero M], M = ∏ q ∈ S, q^2 →
    volume M S n = ∏ q ∈ S, ((q:ℝ)^2-1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro M _ eq
    rw [prod_empty] at eq
    subst M
    simp [volume,within,flag]
  | @insert p S out ih =>
    intro M _ eq
    have hp := h p (mem_insert_self ..)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let V := ∏ q ∈ S, q^2
    have vp : 0 < V := prod_pos fun q hq => pow_pos (hs q hq).pos _
    let _ : NeZero V := ⟨vp.ne'⟩
    have cop : (p^2).Coprime V := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro q hq
      have diff : p ≠ q := fun e => out (e ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr diff).pow_right _
    have dv (q) (hq : q ∈ S) : q^2 ∣ V := dvd_prod_of_mem _ hq
    rw [prod_insert out] at eq
    change M = p^2*V at eq
    subst M
    rw [crt_step n dv cop,prod_insert out,ih hs V rfl]

instance mod_ne_zero (B : ℕ) : NeZero (modulus B) := ⟨(modulus_pos B).ne'⟩

theorem expectation (B n : ℕ) :
    volume (modulus B) (primes B) n / (modulus B:ℝ) = expected B := by
  rw [product_count (primes B) n (fun _ h => (prime_mem.mp h).1.1) (modulus B) rfl]
  unfold modulus expected
  rw [Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have := (prime_mem.mp hp).1.1.pos
  rw [Nat.cast_pow]
  field_simp

open scoped Topology

def inverseSquares : ℕ →*₀ ℝ where
  toFun n := 1 / (n:ℝ)^2
  map_zero' := by norm_num
  map_one' := by norm_num
  map_mul' a b := by simp [mul_pow,mul_comm]

lemma finite_product (ge : 2 ≤ B) :
    expected B = (4/3:ℝ) * ∏ p ∈ Nat.primesBelow (B+1), (1-inverseSquares p) := by
  have e : Nat.primesBelow (B+1) = insert 2 (primes B) := by
    ext p
    rw [Nat.mem_primesBelow,mem_insert,prime_mem]
    constructor
    · rintro ⟨le,pr⟩
      have := pr.two_le
      by_cases h : p = 2
      · exact Or.inl h
      exact Or.inr ⟨⟨pr,by omega⟩,by omega⟩
    rintro (rfl|⟨h,l⟩)
    · exact ⟨by omega,Nat.prime_two⟩
    exact ⟨by omega,h.1⟩
  have no : 2 ∉ primes B := fun h => (lt_irrefl _ (prime_mem.mp h).1.2)
  rw [e,prod_insert no,← mul_assoc]
  have eq : (4/3:ℝ)*(1-inverseSquares 2) = 1 := by norm_num [inverseSquares]
  rw [eq,one_mul]
  rfl

theorem expected_limit : Tendsto expected atTop (𝓝 (8/π^2)) := by
  have su : Summable (fun x => ‖inverseSquares x‖) := hasSum_zeta_two.summable.norm
  have e := EulerProduct.eulerProduct_completely_multiplicative su
  rw [show ∑' n, inverseSquares n = π^2/6 from hasSum_zeta_two.tsum_eq] at e
  have p := Real.pi_pos
  have f := ((e.inv₀ (by positivity)).comp (tendsto_add_atTop_nat 1)).const_mul (4/3:ℝ)
  rw [show (4/3:ℝ)*(π^2/6)⁻¹ = 8/π^2 by field_simp;ring] at f
  apply f.congr'
  filter_upwards [eventually_ge_atTop 2] with b h
  simp only [Function.comp_apply,prod_inv_distrib,inv_inv,finite_product h]

#print axioms expectation
#print axioms expected_limit
end
end DigitLocal
