import Four
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Dirichlet convolution supported on squares. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean
open Classical in
def liftSq (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if IsSquare n then f n.sqrt else 0, by simp⟩

lemma lift_sq (f : ArithmeticFunction ℝ) (n : ℕ) : liftSq f (n^2) = f n := by
  have h : IsSquare (n^2) := ⟨n,pow_two _⟩
  simp [liftSq, h, show (n^2).sqrt = n by rw [pow_two,Nat.sqrt_eq]]

lemma lift_not {f : ArithmeticFunction ℝ} {n : ℕ} (h : ¬IsSquare n) : liftSq f n = 0 := by
  simp [liftSq,h]

lemma lift_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (liftSq f).IsMultiplicative := by
  constructor
  · simpa using (lift_sq f 1).trans hf.1
  intro m n h
  have hs (a b : ℕ) (hc : a.Coprime b) (hab : IsSquare (a*b)) : IsSquare a := by
    obtain ⟨k,hk⟩ := hab
    have hu : IsUnit (GCDMonoid.gcd a b) := by
      change IsUnit (Nat.gcd a b)
      rw [hc.gcd_eq_one]
      exact isUnit_one
    rw [← pow_two] at hk
    obtain ⟨l,hl⟩ := exists_eq_pow_of_mul_eq_pow hu hk
    exact ⟨l,hl.trans (pow_two _)⟩
  by_cases hm : IsSquare m
  case neg =>
    rw [lift_not (fun q => hm (hs _ _ h q)),lift_not hm,zero_mul]
  by_cases hn : IsSquare n
  case neg =>
    rw [lift_not (fun q => hn (hs _ _ h.symm (by rw [mul_comm]; exact q))),lift_not hn,mul_zero]
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨b,rfl⟩ := hn
  have hc : a.Coprime b :=
    (h.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _)
  rw [← pow_two,← pow_two b,← mul_pow, lift_sq, lift_sq, lift_sq,hf.2 hc]

lemma mult_ext {f g : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p^k) = g (p^k)) :
    f = g := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [hf.multiplicative_factorization _ hn,hg.multiplicative_factorization _ hn]
  exact Finsupp.prod_congr fun p hp => h p (Nat.prime_of_mem_primeFactors hp) _

abbrev M : ArithmeticFunction ℝ := ↑μ
def U := liftSq M
def T := (Z*Z).pmul (Z*Z)
lemma mZ : Z.IsMultiplicative := isMultiplicative_zeta.natCast
lemma mM : M.IsMultiplicative := isMultiplicative_moebius.intCast
lemma mU : U.IsMultiplicative := lift_mult mM
lemma mT : T.IsMultiplicative := (mZ.mul mZ).pmul (mZ.mul mZ)

lemma T_eq (n : ℕ) : T n = (n.divisors.card : ℝ)^2 := by
  have h : (Z * Z) n = (n.divisors.card : ℝ) := by
    change ((↑ζ : ArithmeticFunction ℝ) * Z) n = _
    rw [coe_zeta_mul_apply]
    refine (sum_congr rfl (g := fun _ => (1 : ℝ)) fun d hd =>
      zon (Nat.pos_of_mem_divisors hd).ne').trans ?_
    simp
  rw [T,pmul_apply,h,sq]

lemma U_pow {p k : ℕ} (hp : p.Prime) :
    U (p^k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  by_cases hk : k = 0
  · simp [hk,mU.1]
  by_cases he : k = 2
  · subst k
    rw [U,lift_sq]
    simp [M,intCoe_apply,moebius_apply_prime hp]
  rw [ite_eq_right hk,ite_eq_right he]
  by_cases h : IsSquare (p^k)
  · have h' := Nat.isSquare_iff_even_factorization.mp h p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one] at h'
    obtain ⟨m,hm⟩ := h'
    have eq : k = m*2 := by omega
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    rw [U,eq,pow_mul,lift_sq]
    simp [M,intCoe_apply,moebius_apply_prime_pow hp hm0,hm1]
  · exact lift_not h

lemma step {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction ℝ) (k : ℕ) :
    (Z*f) (p^(k+1)) = (Z*f) (p^k) + f (p^(k+1)) := by
  unfold Z
  rw [coe_zeta_mul_apply,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp, sum_range_succ]

lemma zd {p : ℕ} (hp : p.Prime) (k : ℕ) : (Z*Z) (p^k) = k+1 := by
  induction k with
  | zero => simp [(mZ.mul mZ).1]
  | succ k ih => rw [step hp, ih, zon (pow_ne_zero _ hp.ne_zero)]; push_cast; ring

lemma z1 {p : ℕ} (hp : p.Prime) (k : ℕ) : (Z*U) (p^k) = if k ≤ 1 then 1 else 0 := by
  induction k with
  | zero => simp [(mZ.mul mU).1]
  | succ k ih =>
    rw [step hp,ih,U_pow hp]
    split_ifs <;> norm_num <;> omega

lemma z2 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Z*(Z*U)) (p^k) = if k = 0 then 1 else 2 := by
  induction k with
  | zero => simp [(mZ.mul (mZ.mul mU)).1]
  | succ k ih =>
    rw [step hp,ih,z1 hp]
    split_ifs <;> norm_num <;> omega

lemma z3 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Z*(Z*(Z*U))) (p^k) = 2*k+1 := by
  induction k with
  | zero => simp [(mZ.mul (mZ.mul (mZ.mul mU))).1]
  | succ k ih =>
    rw [step hp,ih,z2 hp,ite_eq_right (Nat.succ_ne_zero _)]
    push_cast; ring

theorem identity : T = U * four := by
  rw [four,mul_comm U, mul_assoc, mul_assoc Z, mul_assoc Z Z U]
  apply mult_ext mT (mZ.mul (mZ.mul (mZ.mul (mZ.mul mU))))
  intro p hp k
  rw [T,pmul_apply,zd hp]
  induction k with
  | zero => simp [(mZ.mul (mZ.mul (mZ.mul (mZ.mul mU)))).1]
  | succ k ih =>
    rw [step hp,z3 hp,← ih]
    push_cast; ring
end DivisorMean
