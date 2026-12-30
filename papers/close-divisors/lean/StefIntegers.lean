import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace StefCount
open Finset ArithmeticFunction Real

def Sparse (A : ℝ) (n : ℕ) : Prop :=
  ∀ d e : ℕ, d ∣ n → e ∣ n → d < e → A * d ≤ e

theorem hereditary {A : ℝ} {n m : ℕ} (h : Sparse A n) (hm : m ∣ n) : Sparse A m :=
  fun d e hd he => h d e (dvd_trans hd hm) (dvd_trans he hm)

noncomputable def exceptions (A : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (Sparse A)

theorem mem {n N : ℕ} {A : ℝ} :
    n ∈ exceptions A N ↔ (0 < n ∧ n ≤ N) ∧ Sparse A n := by
  classical
  simp [exceptions]

/-- The integer transfer, including the prime powers and Chebyshev's constant. -/
theorem mass (N : ℕ) (A : ℝ) :
    ∑ n ∈ exceptions A N, log (n:ℝ) ≤
      (Real.log 4+4)*N * ∑ m ∈ exceptions A N, (1:ℝ)/m := by
  classical
  let S := exceptions A N
  let D := S.sigma Nat.divisors
  let T := S.sigma (fun m => Ioc 0 ⌊(N:ℝ)/m⌋₊)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 / z.2,z.2⟩
  have back : ∀ z ∈ D, (f z).1 * (f z).2 = z.1 := by
    intro z hz
    exact Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn f D := by
    rintro ⟨n,d⟩ hn ⟨m,e⟩ hm h
    have h1 := back _ hn
    rw [h, back _ hm] at h1
    have h2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    change d = e at h2
    change m = n at h1
    subst m; subst e; rfl
  have sub : D.image f ⊆ T := by
    intro y hy
    obtain ⟨⟨n,d⟩,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd⟩ := mem_sigma.mp hz
    obtain ⟨⟨hp,hN⟩,hs⟩ := mem.mp hn
    have dd := (Nat.mem_divisors.mp hd).1
    have pd := Nat.pos_of_dvd_of_pos dd hp
    have pm := Nat.div_pos (Nat.le_of_dvd hp dd) pd
    have dn := Nat.div_mul_cancel dd
    apply mem_sigma.mpr
    refine ⟨mem.mpr ⟨⟨pm, (Nat.div_le_self n d).trans hN⟩, hereditary hs ⟨d,dn.symm⟩⟩, ?_⟩
    apply mem_Ioc.mpr
    refine ⟨pd, Nat.le_floor ?_⟩
    change (d:ℝ) ≤ N / ((n/d : ℕ) : ℝ)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (dn.le.trans hN)
  calc
    _ = ∑ z ∈ D, (vonMangoldt z.2 : ℝ) := by
      unfold D S
      rw [sum_sigma]
      simp only [vonMangoldt_sum]
    _ = ∑ z ∈ D.image f, (vonMangoldt z.2 : ℝ) := by rw [sum_image inj]
    _ ≤ ∑ z ∈ T, (vonMangoldt z.2 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ m ∈ S, Chebyshev.psi ((N:ℝ)/m) := by unfold T; rw [sum_sigma]; rfl
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      refine (Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/m by positivity)).trans ?_
      exact le_of_eq (by ring)

/-- No square-root cutoff. Charge log(N/n) directly to N/n. -/
theorem transfer (N : ℕ) (A : ℝ) :
    (exceptions A N).card * Real.log (N:ℝ) ≤
    (Real.log 4+5)*N * ∑ m ∈ exceptions A N, (1:ℝ)/m := by
  classical
  let S := exceptions A N
  have cost : ∑ n ∈ S, (Real.log (N:ℝ) - Real.log (n:ℝ)) ≤
      (N:ℝ) * ∑ n ∈ S, (1:ℝ)/n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨⟨hp,hl⟩,_⟩ := mem.mp hn
    have hp' : 0 < N := hp.trans_le hl
    rw [← Real.log_div (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)/n by positivity)
    rw [← mul_div_assoc, mul_one]
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at cost
  unfold S at cost
  linarith [mass N A]
end StefCount
#print axioms StefCount.hereditary
#print axioms StefCount.mass
#print axioms StefCount.transfer
