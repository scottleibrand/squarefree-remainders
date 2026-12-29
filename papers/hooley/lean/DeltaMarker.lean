import DeltaLocal

/-!
A factor of log n marks one complete prime power, with multiplicity.
Dropping coprimality gives a product of a smaller integer and a sum over
(p,k). Using p^(k+1) ≥ p·2^k keeps the sum over k convergent.
-/
noncomputable section
open Finset Real
namespace DeltaOrder

lemma split_log {n : ℕ} (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  have e : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  calc
    _ = log (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) := congrArg log e
    _ = _ := by
      rw [log_prod]
      · simp only [log_pow]
      intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

private abbrev Mark := Σ _ : ℕ, ℕ
private abbrev Data := Σ _ : ℕ, Mark
private def info (a : Mark) : Data :=
  let n := a.1
  let p := a.2
  let k := n.factorization p
  ⟨n / p^k,⟨k-1,p⟩⟩
private def back (d : Data) : Mark :=
  ⟨d.2.2 ^ (d.2.1 + 1) * d.1,d.2.2⟩

private lemma marked {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  exact (pr.dvd_iff_one_le_factorization nz).mp dv

private lemma recover {a : Mark} (ha : a.2 ∈ a.1.primeFactors) : back (info a) = a := by
  dsimp [back,info]
  rw [Nat.sub_add_cancel (marked ha),Nat.ordProj_mul_ordCompl_eq_self]

def bound (x m k : ℕ) := x / (m*2^k)

private lemma range_bound {x n p : ℕ} (hnx : n ≤ x) (hp : p ∈ n.primeFactors) :
    p ≤ bound x (n / p ^ n.factorization p) (n.factorization p-1) := by
  obtain ⟨pr,_,nz⟩ := Nat.mem_primeFactors.mp hp
  have mpos := Nat.ordCompl_pos p nz
  rw [bound,Nat.le_div_iff_mul_le (by positivity)]
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p
    (Nat.pow_le_pow_left pr.two_le (n.factorization p - 1)))).trans ?_
  rw [← pow_succ',Nat.sub_add_cancel ((pr.dvd_iff_one_le_factorization nz).mp
    (Nat.dvd_of_mem_primeFactors hp)),mul_comm,Nat.ordProj_mul_ordCompl_eq_self]
  exact hnx

variable {f : ArithmeticFunction ℝ}

private def payment (f : ArithmeticFunction ℝ) (m k p : ℕ) : ℝ :=
  f m * (((k:ℝ)+1)*((k:ℝ)+2)^2) * log p

private lemma pay (hf : Admissible f) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    f n * ((n.factorization p:ℝ) * log p) ≤
      payment f (n / p ^ n.factorization p) (n.factorization p - 1) p := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  have mul := hf.mult.2 ((Nat.coprime_ordCompl pr nz).pow_left (n.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self] at mul
  have k : (↑(n.factorization p - 1 : ℕ) : ℝ) + 1 = n.factorization p := by
    exact_mod_cast Nat.sub_add_cancel ((pr.dvd_iff_one_le_factorization nz).mp dv)
  have H := mul_le_mul_of_nonneg_right (hf.pp p pr (n.factorization p))
    (hf.nn (n / p^n.factorization p))
  have H' := mul_le_mul_of_nonneg_right H (mul_nonneg (Nat.cast_nonneg (n.factorization p) (α:=ℝ))
    (log_nonneg (by exact_mod_cast pr.pos : (1:ℝ) ≤ p)))
  rw [mul,payment]
  refine H'.trans_eq ?_
  rw [show (↑(n.factorization p - 1 : ℕ) : ℝ) + 2 = n.factorization p + 1 by linarith,k]
  ring

theorem mark_sum (hf : Admissible f) (x : ℕ) :
    (∑ n ∈ Icc 1 x, f n * log n) ≤
     ∑ m ∈ Icc 1 x, ∑ k ∈ range x, ∑ p ∈ (bound x m k).primesLE,
       f m * (((k:ℝ)+1)*((k:ℝ)+2)^2) * log p := by
  have e (n : ℕ) (hn : n ∈ Icc 1 x) : f n * log n =
      ∑ p ∈ n.primeFactors, f n * ((n.factorization p:ℝ) * log p) := by
    rw [split_log (mem_Icc.mp hn).1,mul_sum]
  rw [sum_congr (s₁:=Icc 1 x) rfl e,sum_sigma']
  simp_rw [sum_sigma' (range x)]
  rw [sum_sigma']
  refine sum_le_sum_of_injOn info ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    exact (recover (mem_sigma.mp ha).2).symm.trans
      ((congrArg back hab).trans (recover (mem_sigma.mp hb).2))
  · intro d hd
    obtain ⟨⟨n,p⟩,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨hn,hp⟩ := mem_sigma.mp ha
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hn
    change 1 ≤ n at hn₀
    change n ≤ x at hnx
    have hlt := Nat.factorization_lt p (by omega : n ≠ 0)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.ordCompl_pos p (by omega : n ≠ 0),
      (Nat.ordCompl_le n p).trans hnx⟩,mem_sigma.mpr ⟨mem_range.mpr ?_,Nat.mem_primesLE.mpr
      ⟨range_bound hnx hp,Nat.prime_of_mem_primeFactors hp⟩⟩⟩
    dsimp [info]
    omega
  · intro a ha
    exact pay hf (mem_sigma.mp ha).2
  · intro d hd _
    have hp := (Nat.mem_primesLE.mp (mem_sigma.mp (mem_sigma.mp hd).2).2).2
    exact mul_nonneg (mul_nonneg (hf.nn _) (by positivity)) (log_nonneg (by exact_mod_cast hp.pos))

#print axioms mark_sum
end DeltaOrder
