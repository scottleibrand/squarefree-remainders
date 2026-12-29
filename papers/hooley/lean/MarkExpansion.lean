import MarkError

/-! A position-wise expansion, valid with repeated indices. Each remaining
mark either joins the distinguished block or stays on the complementary factor. -/
open Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

def splits {A : Type*} [Add A] (h : ℕ → List ℕ → A) (k : ℕ) (J R : List ℕ) : A :=
  match J with
  | [] => h k R
  | j :: Js => splits h (k+j) Js R + splits h k Js (j::R)

def expand (k : ℕ) (J R : List ℕ) : AF := splits (fun i U => L i * F U) k J R

lemma expand_nil (k : ℕ) (R : List ℕ) : expand k [] R = L k * F R := rfl

lemma expand_cons (k j : ℕ) (J R : List ℕ) :
    expand k (j::J) R = expand (k+j) J R + expand k J (j::R) := rfl

def term (n a k : ℕ) (J R : List ℕ) : ℝ :=
  Real.log a ^ k * T (n/a) * mark (shifted a (n/a)) J * mark (P (n/a)) R

theorem expand_divisors (n k : ℕ) (J R : List ℕ) :
    expand k J R n = ∑ a ∈ n.divisors, Λ a * term n a k J R := by
  induction J generalizing k R with
  | nil =>
    rw [expand_nil, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => L k a * F R b)]
    apply sum_congr rfl
    intro a _
    rw [term,mark_nil,L_apply,F_apply]
    ring
  | cons j J ih =>
    rw [expand_cons,ArithmeticFunction.add_apply, ih, ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    simp only [term,mark_cons,shifted,pow_add]
    ring

/-- The convolution side attributed to a single prime, including all its powers. -/
def charge (n p k : ℕ) (J : List ℕ) : ℝ :=
  4 * ∑ i ∈ range (n.factorization p), Real.log p * term n (p^(i+1)) k J []

/-- The actual contribution to the marked divisor sum from that prime. -/
def actual (n p k : ℕ) (J : List ℕ) : ℝ :=
  Real.log p ^ k * mark (P n) J * head n p

lemma charge_sum (n k : ℕ) (J : List ℕ) :
    ((4:ℝ) • expand k J []) n = ∑ p ∈ n.primeFactors, charge n p k J := by
  rw [smul_map,smul_eq_mul,expand_divisors,group_powers,Finset.mul_sum]
  rfl

lemma actual_sum (n k : ℕ) (J : List ℕ) :
    F ((k+1)::J) n = ∑ p ∈ n.primeFactors, actual n p k J := by
  rw [F_apply,mark_cons,P,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [actual,head,pow_succ]
  ring

lemma charge_simple {n p : ℕ} (h : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (k : ℕ) (J : List ℕ) : charge n p k J = actual n p k J := by
  have hp := (Nat.mem_primeFactors.mp h).1
  have hn := (Nat.mem_primeFactors.mp h).2.2
  rw [charge, he, sum_range_one, Nat.zero_add,pow_one, term, mark_nil, actual,
      head, T_top hp hn, he, pow_one,P_simple h he]
  push_cast
  ring

lemma term_nn (n a k : ℕ) (J R : List ℕ) : 0 ≤ term n a k J R :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
    (T_nn _)) (mark_nn (shifted_nn _ _) _)) (mark_nn (P_nn _) _)

lemma charge_nn (n p k : ℕ) (J : List ℕ) : 0 ≤ charge n p k J :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (term_nn _ _ _ _ _))

lemma actual_nn (n p k : ℕ) (J : List ℕ) : 0 ≤ actual n p k J :=
  mul_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
    (mark_nn (P_nn _) _)) (head_nn _ _)

#print axioms expand_divisors
#print axioms charge_simple
#print axioms actual_sum
#print axioms charge_sum

end PrimeLogs
