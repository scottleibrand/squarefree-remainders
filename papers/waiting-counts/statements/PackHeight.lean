import PackSupport
import Mathlib.Data.Nat.GCD.BigOperators

namespace Pack
open Finset Real Filter
open scoped Classical Topology
noncomputable section
open MvPolynomial
variable {k n m r : ℕ}
open Defect
variable {S T : Finset ℕ} {u v : ℚ} {B δ ε : ℝ}

/-- Only a lower bound on the height from one ratio is used. -/
def ABC : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ P : Poly (k+1), P ≠ 0 ∧ ∃ C : ℝ,
    ∀ (y : Fin (k+1) → ℚ) (s : ℚ) (S : Finset ℕ) (m d : ℕ),
      0 < s → (∑ i, y i) = s → eval y P ≠ 0 →
      (∀ p ∈ S, p.Prime) → (∀ i, supported S (y i / s)) →
      0 < d → m.Coprime d → y (Fin.last k)/s = (m:ℚ)/d →
      log d ≤ (1+ε)*weight S + C

lemma homogeneous (k : ℕ) (s u : ℚ) (x : Fin k → ℚ) (i : Fin (k+1)) :
    carve k (s*u) x i = s * carve k u x i := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [carve,mul_assoc]
    | succ i =>
      rw [carve,carve,Fin.cons_succ,Fin.cons_succ,mul_assoc s,ih]

lemma normalize (k : ℕ) {s : ℚ} (hp : 0 < s) (x : Fin k → ℚ) (i : Fin (k+1)) :
    carve k s x i / s = carve k 1 x i := by
  have v := homogeneous k s 1 x i
  rw [mul_one] at v
  rw [v,mul_div_cancel_left₀ _ hp.ne']

def share (n a : ℕ) := (a:ℚ)/n

lemma complement (np : 0 < n) (lo : m < n) : 1-share n m = share n (n-m) := by
  unfold share
  rw [Nat.cast_sub lo.le]
  field_simp

lemma ratio (s : ℚ) (sp : 0 < s) (np : 0 < n) (a : Fin k → ℕ)
    (h : ∀ i, a i < n ∧ (a i).Coprime n) :
    ∃ m : ℕ, m.Coprime (n^k) ∧
      carve k s (fun i => share n (a i)) (Fin.last k) /s = (m:ℚ)/(n^k:ℕ) := by
  refine ⟨∏ i, (n-a i),?_,?_⟩
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    exact fun i _ => (Nat.coprime_self_sub_left (h i).1.le).mpr (h i).2
  rw [normalize _ sp,final,one_mul]
  simp only [show ∀ i, 1-share n (a i) = share n (n-a i) from fun i => complement np (h i).1]
  simp only [share,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]

#print axioms ratio
end
end Pack
