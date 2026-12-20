import StopBound

/-! Count through X unless the first 2j tests can be blocked by primes
of product < 2^j, where j = floor(log_8 X). -/
namespace ShiftGap.Rankin
open Finset Real
noncomputable section
open scoped Classical

def level (X : ℕ) := Nat.log 8 X
def light (X n : ℕ) := cheap powers (2*level X) (2^level X) n

theorem scale {X : ℕ} (hX : 0 < X) :
    let B := (2:ℕ)^level X
    B^3 ≤ X ∧ X ≤ 8*B^3 := by
  have eq : ((2:ℕ)^level X)^3 = 8^level X := by
    rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num
  dsimp only
  rw [eq,mul_comm 8,← pow_succ]
  exact ⟨Nat.pow_log_le_self 8 hX.ne',(Nat.lt_pow_succ_log_self (by decide) X).le⟩

lemma absorb_level {ε : ℝ} (he : 0 < ε) (j : ℕ) :
    (j:ℝ) ≤ 1 / ((2:ℝ)^ε-1) * (((2:ℝ)^j)^2)^ε := by
  have one := one_lt_rpow (by norm_num : (1:ℝ) < 2) he
  have bound := one_add_mul_le_pow (by linarith : -2 ≤ (2:ℝ)^ε-1) j
  rw [show 1+((2:ℝ)^ε-1)=(2:ℝ)^ε by ring,← rpow_mul_natCast (by norm_num),
    mul_comm ε,rpow_natCast_mul (by norm_num)] at bound
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by linarith)]
  apply le_trans (by linarith : (j:ℝ)*(2^ε-1) ≤ ((2:ℝ)^j)^ε)
  exact rpow_le_rpow (by positivity) (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) he.le

lemma absorb_power {B X : ℕ} {ε : ℝ} (he : 0 < ε) (b : 0 < B) (size : B^3 ≤ X) :
    (B:ℝ)^2 * ((B:ℝ)^2)^ε ≤ (X:ℝ)^(2/3+ε) := by
  have one : 1 ≤ (B:ℝ) := by exact_mod_cast b
  apply le_trans _ (rpow_le_rpow (by positivity) (by exact_mod_cast size : (B:ℝ)^3 ≤ X)
    (by linarith : 0 ≤ 2/3+ε))
  calc
    _ = (B:ℝ)^(↑(2:ℕ) + ↑(2:ℕ)*ε) := by
      rw [rpow_add (by positivity),rpow_natCast,rpow_natCast_mul (by positivity)]
    _ ≤ (B:ℝ)^(↑(3:ℕ)*(2/3+ε)) := by apply rpow_le_rpow_of_exponent_le one;push_cast;linarith
    _ = _ := rpow_natCast_mul (by positivity) _ _

def C (K ε : ℝ) := 1 + 16/((2:ℝ)^ε-1) + 9*K

theorem positive {K ε : ℝ} (h : 1 ≤ K) (he : 0 < ε) : 0 < C K ε := by
  have one := one_lt_rpow (by norm_num : (1:ℝ) < 2) he
  have : 0 < (2:ℝ)^ε-1 := by linarith
  have : 0 < K := by linarith
  unfold C
  positivity

theorem calc_rate {X : ℕ} (hX : 0 < X) {K ε : ℝ} (h : 1 ≤ K) (he : 0 < ε) :
    let j := level X
    let B := (2:ℕ)^j
    (2:ℝ)^(2*j) + X * (((2*j:ℕ):ℝ)/B) + price X B B ε * K ≤ C K ε * (X:ℝ)^(2/3+ε) := by
  let j := level X
  let B := (2:ℕ)^j
  let U := ((B:ℝ)^2)^ε
  have bp : 0 < B := by unfold B;positivity
  have one : 1 ≤ U := one_le_rpow (one_le_pow₀ (by exact_mod_cast bp : 1 ≤ (B:ℝ))) he.le
  obtain ⟨low,hi⟩ : B^3 ≤ X ∧ X ≤ 8*B^3 := scale hX
  have bd : (X:ℝ)/B ≤ 8*(B:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity),mul_assoc,← pow_succ]
    exact_mod_cast hi
  have bj : (j:ℝ) ≤ 1/(2^ε-1)*U := by
    simpa [U,B] using absorb_level he j
  have gt : 0 < 2^ε-(1:ℝ) := by
    linarith [one_lt_rpow (by norm_num : (1:ℝ) < 2) he]
  have kp : 0 < K := by linarith
  have c1 : (2:ℝ)^(2*j) ≤ (B:ℝ)^2 * U := by
    have eq : (2:ℝ)^(2*j) = (B:ℝ)^2 := by rw [mul_comm,pow_mul];simp [B]
    rw [eq];exact le_mul_of_one_le_right (by positivity) one
  have c2 : (X:ℝ) * (((2*j:ℕ):ℝ)/B) ≤ 8*(B:ℝ)^2 * (2*(1/(2^ε-1)*U)) := by
    push_cast
    rw [← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul bd (mul_le_mul_of_nonneg_left bj (by norm_num)) (by positivity) (by positivity)
  have c3 : price X B B ε * K ≤ (8*(B:ℝ)^2 + (B:ℝ)^2) * U * K := by
    unfold price
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_left bd _) (by positivity)) kp.le
  exact (add_le_add (add_le_add c1 c2) c3).trans ((le_of_eq (by
    change _ = C K ε * ((B:ℝ)^2*U)
    unfold C
    ring)).trans (mul_le_mul_of_nonneg_left (absorb_power he bp low) (positive h he).le))

/-- Unconditional power saving away from inexpensive finite-window obstructions. -/
theorem rate {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : ℕ} {A : Finset ℕ},
    0 < X → (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
    (∀ n ∈ A, Fails n) → (∀ n ∈ A, ¬ light X n) →
    (A.card:ℝ) ≤ D * (X:ℝ)^(2/3+ε) := by
  obtain ⟨K,hk,bd⟩ := finite he
  refine ⟨C K ε,positive hk he,?_⟩
  intro X A hx up odd bad hard
  exact (bd (B:=2^level X) (L:=2*level X) (T:=2^level X)
    (by positivity) (by positivity) up odd bad hard).trans (calc_rate hx hk he)

end
end ShiftGap.Rankin
