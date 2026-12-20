import Fresh

/-! Exact total weight of the branches of the adaptive tree. Each path
chooses fresh primes. We pay an ordered-injection coefficient r! e_r. -/
namespace ShiftGap.Window
open Finset Real
noncomputable section
open scoped Classical

def coeff (S : Finset ℕ) (r : ℕ) :=
  ∑ t ∈ powersetCard r S, ∏ q ∈ t, wt q

def ways (S : Finset ℕ) (r : ℕ) := (r.factorial:ℝ) * coeff S r

theorem coeff_nn (S : Finset ℕ) (r : ℕ) : 0 ≤ coeff S r :=
  sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold wt;positivity))

theorem ways_nn (S : Finset ℕ) (r : ℕ) : 0 ≤ ways S r :=
  mul_nonneg (by positivity) (coeff_nn ..)

theorem ways_zero (S : Finset ℕ) : ways S 0 = 1 := by simp [ways,coeff]

theorem with_fixed {S : Finset ℕ} (r : ℕ) {q : ℕ} (hq : q ∈ S) :
    wt q * coeff (S.erase q) r =
    ∑ t ∈ powersetCard (r+1) S, if q ∈ t then ∏ p ∈ t, wt p else 0 := by
  rw [coeff,mul_sum,← sum_filter]
  apply sum_bij (fun t _ => insert q t)
  · intro t ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    have out : q ∉ t := fun h => notMem_erase q S (sub h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hq
      (sub.trans (erase_subset ..)),by rw [card_insert_of_notMem out,card]⟩,mem_insert_self ..⟩
  · intro a ha b hb he
    have outa : q ∉ a := fun h => notMem_erase q S ((mem_powersetCard.mp ha).1 h)
    have outb : q ∉ b := fun h => notMem_erase q S ((mem_powersetCard.mp hb).1 h)
    simpa only [erase_insert outa,erase_insert outb] using congrArg (fun s => erase s q) he
  · intro u hu
    obtain ⟨mem,contains⟩ := mem_filter.mp hu
    obtain ⟨sub,card⟩ := mem_powersetCard.mp mem
    refine ⟨u.erase q,mem_powersetCard.mpr ⟨erase_subset_erase q sub,?_⟩,insert_erase contains⟩
    rw [card_erase_of_mem contains,card];omega
  · intro t ht
    have out : q ∉ t := fun h => notMem_erase q S ((mem_powersetCard.mp ht).1 h)
    exact (prod_insert out).symm

theorem coeff_rec (S : Finset ℕ) (r : ℕ) :
    ∑ q ∈ S, wt q * coeff (S.erase q) r = ((r:ℝ)+1)*coeff S (r+1) := by
  calc
    _ = ∑ q ∈ S, ∑ t ∈ powersetCard (r+1) S, if q ∈ t then ∏ p ∈ t, wt p else 0 :=
      sum_congr rfl (fun _ hq => with_fixed r hq)
    _ = _ := by
      rw [sum_comm,coeff,mul_sum]
      apply sum_congr rfl
      intro t ht
      obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
      rw [← sum_filter,show S.filter (fun q => q ∈ t) = t by
        ext q; exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩,
        sum_const,nsmul_eq_mul,card,Nat.cast_add,Nat.cast_one]

theorem ways_rec (S : Finset ℕ) (r : ℕ) :
    ∑ q ∈ S, wt q * ways (S.erase q) r = ways S (r+1) := by
  calc
    _ = (r.factorial:ℝ)*∑ q ∈ S, wt q * coeff (S.erase q) r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      unfold ways
      ring
    _ = _ := by rw [coeff_rec,ways,Nat.factorial_succ];push_cast;ring

def euler (S : Finset ℕ) (z : ℝ) := ∏ q ∈ S, (1+z*wt q)

theorem euler_bound (S : Finset ℕ) (r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z^r * coeff S r ≤ euler S z := by
  rw [euler,prod_one_add,coeff,mul_sum]
  calc
    _ = ∑ t ∈ powersetCard r S, ∏ q ∈ t, z * wt q := by
      apply sum_congr rfl
      intro t ht
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
      exact fun _ _ _ => prod_nonneg (fun _ _ => by unfold wt;positivity)

end
end ShiftGap.Window
