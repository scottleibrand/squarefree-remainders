import FibreExtra

/-! Bound all intersections with one chosen cover. Only primes outside it entail an additional local cost. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def mult (δ : ℝ) (s : Finset ℕ) (L T : ℕ) :=
  ∏ q ∈ primes T, (1 + if q ∉ s then fare δ L q else 1)

lemma choices (s : Finset ℕ) (L T : ℕ) :
    (∑ t ∈ menu T, ∏ p ∈ t \ s, fare δ L p) ≤ mult δ s L T := by
  unfold mult
  rw [prod_one_add]
  simp only [sdiff_eq_filter,prod_filter]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intro t _ _
  exact prod_nonneg (fun p _ => by split;exact fare_pos ..;exact zero_le_one)

lemma intersections (ep : 0 < δ) (hs : s ∈ menu T) (ht : t ∈ menu T)
    (small : T^3 ≤ X) (hx : ∀ n ∈ A, n ≤ X) (c L : ℕ) :
    ((A.filter (fun n => holds c L s n ∧ holds c L t n)).card:ℝ)
      ≤ 72*X*(X:ℝ)^δ*((G c L s).card/(M s:ℝ)) * ∏ p ∈ t \ s, fare δ L p := by
  have e : 72*X*(X:ℝ)^δ*((G c L s).card/(M s:ℝ)) * (∏ p ∈ t \ s, fare δ L p) =
      ∑ _ ∈ G c L s, 2*X/(modulus s:ℝ) * (X:ℝ)^δ * ∏ p ∈ t \ s, fare δ L p := by
    rw [M,sum_const,nsmul_eq_mul,Nat.cast_mul]
    norm_num
    ring
  rw [e]
  apply union (G c L s) (fun a n => n%M s = a) _ (fun n h =>
    ⟨_,(mem_filter.mp h).2.1,rfl⟩)
  intro a _ B sub same
  apply inflated hs ht small ep (fun n hn => hx n (mem_filter.mp (sub hn)).1)
  · intro n hn m hm p hp
    have eq : n ≡ m [MOD M s] := (same n hn).trans (same m hm).symm
    exact eq.of_dvd (contains (mem_insert_of_mem hp))
  intro n hn p hp
  exact (applied (mem_filter.mp (sub hn)).2.2).2.2.2 p (mem_sdiff.mp hp).1

def votes (c L T n : ℕ) : ℝ := ∑ s ∈ menu T, if holds c L s n then 1 else 0

lemma pairs (A : Finset ℕ) (c L T : ℕ) :
    (∑ n ∈ A, (votes c L T n)^2) =
    ∑ s ∈ menu T, ∑ t ∈ menu T,
      ((A.filter (fun n => holds c L s n ∧ holds c L t n)).card:ℝ) := by
  simp only [votes,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_boole]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp_all

theorem second (ep : 0 < δ) (small : T^3 ≤ X) (hx : ∀ n ∈ A, n ≤ X)
    (budget : ∀ s ∈ menu T, mult δ s L T ≤ C) (c : ℕ) :
    ∑ n ∈ A, (votes c L T n)^2 ≤ 72*X*(X:ℝ)^δ*mass c L T*C := by
  rw [pairs,mass,mul_sum,sum_mul]
  apply sum_le_sum
  intro s hs
  apply (sum_le_sum (fun t ht => intersections ep hs ht small hx c L)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((choices s L T).trans (budget s hs)) (by positivity)

end
end ShiftGap.Price.Fibre
