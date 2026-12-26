import FullFailLocal

/-! Take the odd inputs divisible by every screened odd prime.
Subtracting a positive power of two avoids every screened prime
square. A separate cover on larger primes forces the true success
rate as close to zero as desired, on a full subprogression. -/
namespace FullScreen
open Finset Filter ShiftGap ShiftGap.Envelope PowerStatement ScreenStatement
open scoped Classical
noncomputable section

lemma perfect {B n : ℕ} (odd : Odd n) (init : 9 ≤ n)
    (vanish : ∀ p ≤ B, Allowed p → p ∣ n) : truncated B 1 n = 1 := by
  have pass (s) (hs : s ∈ eligibleSets 1 n) :
      ∀ p ≤ B, ¬ hits (n - ∑ i ∈ s, (2:ℕ)^i) p := by
    obtain ⟨ht,not4⟩ := mem_filter.mp hs
    obtain ⟨u,lt⟩ := mem_filter.mp ht
    rintro p le ⟨pr,dv⟩
    by_cases e : p = 2
    · subst p
      exact not4 dv
    have big : 2 < p := lt_of_le_of_ne pr.two_le (Ne.symm e)
    have div := (Nat.dvd_sub_iff_right lt.le (vanish p le ⟨pr,big⟩)).mp
      (Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) dv)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp u).2
    rw [sum_singleton] at div
    exact big.not_ge (Nat.le_of_dvd (by decide) (pr.dvd_of_dvd_pow div))
  have present : {1} ∈ eligibleSets 1 n := by
    have h : 1 ≤ H n := Nat.le_log_of_pow_le (by decide) (by omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨singleton_subset_iff.mpr (mem_Ioc.mpr ⟨by decide,h⟩),card_singleton _⟩,?_⟩,?_⟩
    · rw [sum_singleton,pow_one]
      omega
    rw [sum_singleton,pow_one]
    rw [Nat.odd_iff] at odd
    omega
  have pos : 0 < JointStatement.D 1 n := card_pos.mpr ⟨_,present⟩
  have full (P : ℕ → Prop) (all : ∀ s ∈ eligibleSets 1 n, P (n - ∑ i ∈ s, (2:ℕ)^i)) :
      sampleRate P 1 n = 1 := by
    rw [sampleRate,filter_true_of_mem all]
    exact div_self (Nat.cast_pos.mpr pos).ne'
  exact full (fun y => ∀ p ≤ B, ¬ hits y p) pass

theorem locally_bad (pattern : FullStatement.nested) : FullStatement.catastrophic := by
  intro B _ η hη
  let s := (Icc 3 B).filter Nat.Prime
  have hs : Good s := fun p h =>
    ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).1⟩
  have odd : Odd (modulus s) := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right fun q hq => (coprime_two (hs q hq)).pow_right _)
  obtain ⟨D,b,dp,dv,br,ev⟩ :=
    pattern _ _ (mod_pos hs) odd _ (sub_pos.mpr hη)
  refine ⟨D,b,dp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 9] with n ok init eq
  obtain ⟨ord,fit,low⟩ := ok eq
  refine ⟨ord,fit,perfect ord init ?_,low⟩
  have div : modulus s ∣ n := Nat.modEq_zero_iff_dvd.mp
    (((eq.of_dvd dv).trans br).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  intro p le pr
  have hp : p ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.2,le⟩,pr.1⟩
  exact Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) ((dvd_prod_of_mem (fun q => q^2) hp).trans div)

theorem subfamilies (unb : ¬FullStatement.finiteMass) : FullStatement.nested :=
  fun _ _ dp odd _ tp => subprogression unb dp odd tp

theorem disaster (unb : ¬FullStatement.finiteMass) : FullStatement.catastrophic :=
  locally_bad (subfamilies unb)

#print axioms locally_bad
#print axioms subfamilies
#print axioms disaster

end
end FullScreen
