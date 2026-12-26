import GapDigits

/-! Elementary logarithmic estimates for the cost of freezing digits.
All logs below are natural. -/
namespace WeightedGap
open Finset Real
noncomputable section
open scoped Classical

theorem log_divisors {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ P, (if p ∣ n then log (p:ℝ) else 0) ≤ log (n:ℝ) := by
  let Q := P.filter (fun p => p ∣ n)
  have sub : Q ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨h,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr p h,d,hn.ne'⟩
  have le := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset Q n.primeFactors (fun p => p)
    sub).trans (Nat.prod_primeFactors_dvd n))
  have pos (p : ℕ) (hp : p ∈ Q) : 0 < (p:ℝ) := by
    exact_mod_cast (pr p (mem_filter.mp hp).1).pos
  rw [← sum_filter]
  change (∑ p ∈ Q, log (p:ℝ)) ≤ _
  rw [← log_prod (fun p hp => (pos p hp).ne')]
  exact log_le_log (prod_pos pos) (by rw [← Nat.cast_prod];exact_mod_cast le)

theorem log_multiples {u p : ℕ} (hp : p.Prime) (hu : p ≤ u) :
    (u:ℝ) * (log (p:ℝ) / p) ≤
      2 * ∑ n ∈ Ioc 0 u, (if p ∣ n then log (p:ℝ) else 0) := by
  let s := (Ioc 0 u).filter (fun n => p ∣ n)
  have le : (Ioc 0 (u/p)).card ≤ s.card := by
    apply card_le_card_of_injOn (fun i => p*i)
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos lo,
        (Nat.mul_le_mul_left p up).trans (Nat.mul_div_le ..)⟩,dvd_mul_right ..⟩
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
  rw [Nat.card_Ioc,Nat.sub_zero] at le
  have h : u ≤ 2 * s.card * p := by
    have := Nat.div_pos hu hp.pos
    calc
      _ ≤ u/p*p+p := (Nat.lt_div_mul_add hp.pos).le
      _ = (u/p+1)*p := by ring
      _ ≤ _ := Nat.mul_le_mul_right p (by omega)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  calc
    _ ≤ (2 * (s.card:ℝ) * p) * (log (p:ℝ) / p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h)
        (div_nonneg (log_natCast_nonneg _) (by positivity))
    _ = 2 * ((s.card:ℝ) * log (p:ℝ)) := by
      have h0 := hp.pos
      field_simp

/-- A factorial double count suffices, with no prime number theorem. -/
theorem log_prime_ratio {u : ℕ} (hu : 0 < u) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (sm : ∀ p ∈ P, p ≤ u) :
    ∑ p ∈ P, log (p:ℝ) / p ≤ 2 * log (u:ℝ) := by
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ) by exact_mod_cast hu)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * ∑ n ∈ Ioc 0 u, (if p ∣ n then log (p:ℝ) else 0) :=
      sum_le_sum (fun p hp => log_multiples (pr p hp) (sm p hp))
    _ = 2 * ∑ n ∈ Ioc 0 u, ∑ p ∈ P, (if p ∣ n then log (p:ℝ) else 0) := by
      rw [← mul_sum,sum_comm]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 u, log (u:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro n hn
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
      exact (log_divisors pr lo).trans (log_le_log (by exact_mod_cast lo) (by exact_mod_cast hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero];ring

def Cost (P : Finset ℕ) (F : Groups) : ℝ := ∑ p ∈ P, (depthSum (F p):ℝ) * log p

def frozen (F : Groups) (p : ℕ) := freeze p (F p)

def remain (F : Groups) (p : ℕ) := (F p).filter (fun c => frozen F p < c.j)

def period (a : ℕ → ℕ) (P : Finset ℕ) := ∏ p ∈ P, p ^ a p

theorem period_ready (t : ℕ) (a : ℕ → ℕ) {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    Ready t a P (period a P) t := by
  refine ⟨prod_pos (fun p hp => Nat.pow_pos (pr p hp).pos),?_⟩
  intro p hp
  refine ⟨Nat.ModEq.refl _,∏ q ∈ P.erase p, q ^ a q,?_,(prod_erase_mul P _ hp).symm⟩
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  exact ((Nat.coprime_primes (pr q mem) (pr p hp)).mpr ne).pow_left _

theorem log_period (a : ℕ → ℕ) {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    log (period a P : ℝ) = ∑ p ∈ P, (a p:ℝ)*log p := by
  unfold period
  rw [Nat.cast_prod,log_prod]
  · simp only [Nat.cast_pow,log_pow]
  intro p hp
  have := (pr p hp).pos
  positivity

theorem clean_remaining {P : Finset ℕ} {F : Groups} {t : ℕ}
    (pr : ∀ p ∈ P, p.Prime) (valid : ∀ p ∈ P, ∀ c ∈ F p, c.valid t p) :
    ∀ p ∈ P, Clean t (frozen F) (remain F) p := by
  intro p hp
  refine ⟨pr p hp,fun c hc => ⟨valid p hp c (mem_filter.mp hc).1,(mem_filter.mp hc).2⟩,?_⟩
  rw [mass,remain,sum_filter]
  exact freeze_le p (F p)

theorem price_one {p : ℕ} (hp : p.Prime) (u : ℕ) (F : Groups) :
    (u:ℝ)*((frozen F p:ℝ)*log p) ≤
    (if p ≤ u then (u:ℝ)^2*(log (p:ℝ)/p) else 0) +
      8*((depthSum (F p):ℝ)*log p) := by
  let a := frozen F p
  have step : (p:ℝ)*(a:ℝ)^2 ≤ 8 * (depthSum (F p):ℝ) := freeze_cost hp _
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ll := log_natCast_nonneg p
  by_cases h : p ≤ u
  · rw [ite_eq_left h]
    have b : (u:ℝ)*(a:ℝ) ≤ (u:ℝ)^2/p + 8 * depthSum (F p) := by
      rw [← sub_le_iff_le_add,le_div_iff₀ h0]
      nlinarith [sq_nonneg ((p:ℝ)*a-u),
        mul_le_mul_of_nonneg_left step h0.le,
        mul_nonneg (mul_nonneg h0.le (Nat.cast_nonneg (α:=ℝ) u))
          (Nat.cast_nonneg (α:=ℝ) a)]
    convert mul_le_mul_of_nonneg_right b ll using 1 <;> ring
  rw [ite_eq_right h,zero_add]
  have b : u*a ≤ p*a^2 := by
    have le : a ≤ a^2 := by nlinarith
    exact Nat.mul_le_mul (le_of_not_ge h) le
  have l : (u:ℝ)*(a:ℝ) ≤ 8*depthSum (F p) := le_trans (by exact_mod_cast b) step
  convert mul_le_mul_of_nonneg_right l ll using 1 <;> ring

theorem log_cost {P : Finset ℕ} {F : Groups} {u : ℕ} (hu : 0 < u)
    (pr : ∀ p ∈ P, p.Prime) (budget : Cost P F ≤ 2*(u:ℝ)^2*log u) :
    log (period (frozen F) P:ℝ) ≤ 18*u*log u := by
  let Q := P.filter (fun p => p ≤ u)
  have small : ∑ p ∈ Q, log (p:ℝ)/p ≤ 2*log u :=
    log_prime_ratio hu (fun p hp => pr p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ) by exact_mod_cast hu)
  rw [log_period _ pr,mul_sum]
  calc
    _ ≤ ∑ p ∈ P, ((if p ≤ u then (u:ℝ)^2*(log (p:ℝ)/p) else 0) +
        8*((depthSum (F p):ℝ)*log p)) := sum_le_sum (fun p hp => price_one (pr p hp) u F)
    _ = (u:ℝ)^2 * (∑ p ∈ Q, log (p:ℝ)/p) + 8*Cost P F := by
      rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum];rfl
    _ ≤ (u:ℝ)^2 * (2*log u) + 8*(2*(u:ℝ)^2*log u) := by gcongr
    _ = _ := by ring

theorem bound_period {P : Finset ℕ} {F : Groups} {u : ℕ} (hu : 0 < u)
    (pr : ∀ p ∈ P, p.Prime) (budget : Cost P F ≤ 2*(u:ℝ)^2*log u) :
    period (frozen F) P ≤ u^(18*u) := by
  have h := log_cost hu pr budget
  have h0 := (period_ready 0 (frozen F) pr).1
  have goal : (period (frozen F) P:ℝ) ≤ (u:ℝ)^(18*u) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    push_cast
    exact h
  exact_mod_cast goal

theorem mass_one {p : ℕ} (hp : p.Prime) (F : Groups) :
    mass (frozen F) (remain F) p * (p:ℝ) ≤ depthSum (F p) := by
  rw [mass,sum_mul,depthSum,Nat.cast_sum]
  calc
    _ ≤ ∑ c ∈ remain F p, (c.j:ℝ) := by
      apply sum_le_sum
      intro c hc
      have big := (mem_filter.mp hc).2
      have le : p ≤ scale (frozen F p) p c := by
        simpa only [pow_one,scale] using Nat.pow_le_pow_right hp.pos
          (show 1 ≤ c.j - frozen F p by omega)
      have pos := hp.pos.trans_le le
      rw [weight,one_div,inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast le.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < c.j))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)

theorem total_mass {P : Finset ℕ} {F : Groups} {u t : ℕ} (hu : 3 ≤ u)
    (clean : ∀ p ∈ P, Clean t (frozen F) (remain F) p)
    (budget : Cost P F ≤ 2*(u:ℝ)^2*log u) :
    ∑ p ∈ P, mass (frozen F) (remain F) p ≤ 5*(u:ℝ)/2 := by
  have h0 : 1 < (u:ℝ) := by exact_mod_cast (by omega : 1 < u)
  have ll := log_pos h0
  let M : ℝ := (u:ℝ)*log u
  let Q := P.filter (fun p => p ≤ u)
  have card : Q.card ≤ u := by
    have sub : Q ⊆ Ioc 0 u := by
      intro p hp
      obtain ⟨h,b⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(clean p h).1.pos,b⟩
    simpa using card_le_card sub
  apply le_of_mul_le_mul_right _ (show 0 < M by unfold M;positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ P, ((if p ≤ u then (1:ℝ)/2*M else 0) + (depthSum (F p):ℝ)*log p) := by
      apply sum_le_sum
      intro p hp
      by_cases h : p ≤ u
      · rw [ite_eq_left h]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (clean p hp).2.2 (by unfold M;positivity))
          (mul_nonneg (by positivity) (log_natCast_nonneg p))
      rw [ite_eq_right h,zero_add]
      have e : (u:ℝ) ≤ p := by exact_mod_cast (le_of_not_ge h)
      unfold M
      rw [← mul_assoc]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left e (mass_nn ..)).trans
        (mass_one (clean p hp).1 F)) (log_le_log (by positivity) e) ll.le (by positivity)
    _ = (Q.card:ℝ)*(1/2*M) + Cost P F := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul];rfl
    _ ≤ (u:ℝ)*(1/2*M) + 2*(u:ℝ)^2*log u :=
      add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by unfold M;positivity)) budget
    _ = _ := by unfold M;ring

theorem length_cost {P : Finset ℕ} {F : Groups}
    (pr : ∀ p ∈ P, p.Prime) :
    (lengthF (remain F) P:ℝ) ≤ 2 * Cost P F := by
  rw [lengthF,Nat.cast_sum,Cost,mul_sum]
  apply sum_le_sum
  intro p hp
  have card : (remain F p).card ≤ depthSum (F p) := by
    calc
      _ = ∑ _c ∈ remain F p, (1:ℕ) := by simp
      _ ≤ ∑ c ∈ remain F p, c.j := by
        apply sum_le_sum
        intro c hc
        have := (mem_filter.mp hc).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have lg : 1 ≤ 2*log (p:ℝ) := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<2)
      (show 2 ≤ (p:ℝ) by exact_mod_cast (pr p hp).two_le)]
  calc
    _ ≤ (depthSum (F p):ℝ) := by exact_mod_cast card
    _ ≤ (depthSum (F p):ℝ)*(2*log (p:ℝ)) := le_mul_of_one_le_right (by positivity) lg
    _ = _ := by ring

theorem total_length {P : Finset ℕ} {F : Groups} {u : ℕ} (hu : 3 ≤ u)
    (pr : ∀ p ∈ P, p.Prime) (budget : Cost P F ≤ 2*(u:ℝ)^2*log u) :
    1 + (lengthF (remain F) P:ℝ) ≤ (u:ℝ)^4 := by
  have h3 : 3 ≤ (u:ℝ) := by exact_mod_cast hu
  have lg := log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith)
  have step : 1 + 4*log (u:ℝ) ≤ (u:ℝ)^2 := by nlinarith [sq_nonneg ((u:ℝ)-3)]
  nlinarith [length_cost (F:=F) pr,mul_le_mul_of_nonneg_left step (sq_nonneg (u:ℝ))]

end
end WeightedGap
