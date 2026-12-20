import GapSieve

/-! Enlarge avoiding classes to prime-power classes and freeze enough low
digits to make the remaining local mass at most a half. -/
namespace WeightedGap
open Finset
noncomputable section
open scoped Classical

/-- A class missed by t enlarges to a class at the first differing p-adic digit. -/
theorem project {t v d : ℕ} (hd : 0 < d) (miss : ¬ t ≡ v [MOD d]) :
    ∃ p : ℕ, ∃ c : Digit, p.Prime ∧ c.valid t p ∧ p^c.j ∣ d ∧
      ∀ x : ℕ, x ≡ v [MOD d] → c.hit p x := by
  let diff := max t v - min t v
  have key (m : ℕ) : t ≡ v [MOD m] ↔ m ∣ diff := by
    unfold diff
    rcases le_total t v with h|h
    · rw [max_eq_right h,min_eq_left h,Nat.modEq_iff_dvd' h]
    · rw [max_eq_left h,min_eq_right h,Nat.ModEq.comm,Nat.modEq_iff_dvd' h]
  have nd : ¬ d ∣ diff := mt (key d).mpr miss
  have ne : diff ≠ 0 := by intro he;exact nd (by rw [he];simp)
  rw [← Nat.factorization_prime_le_iff_dvd hd.ne' ne] at nd
  push Not at nd
  obtain ⟨p,hp,lt⟩ := nd
  let j := diff.factorization p + 1
  have div : p^j ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr lt
  have small : t ≡ v [MOD p^(j-1)] :=
    (key _).mpr ((hp.pow_dvd_iff_le_factorization ne).mpr (by simp [j]))
  have big : ¬t ≡ v [MOD p^j] := by
    rw [key,hp.pow_dvd_iff_le_factorization ne]
    simp [j]
  have red : v % p^j ≡ v [MOD p^j] := Nat.mod_mod ..
  refine ⟨p,⟨j,v%p^j⟩,hp,⟨Nat.succ_pos _,Nat.mod_lt _ (Nat.pow_pos hp.pos),
    (red.of_dvd (pow_dvd_pow p (show j-1 ≤ j by omega))).trans small.symm,
    fun e => big (Nat.ModEq.trans e red)⟩,div,?_⟩
  exact fun x h => (h.of_dvd div).trans red.symm

def depthSum (F : Finset Digit) := ∑ c ∈ F, c.j

def zeta (p : ℕ) (F : Finset Digit) (a : ℕ) :=
  ∑ c ∈ F, if a < c.j then weight a p c else 0

theorem enough (p : ℕ) (F : Finset Digit) : ∃ a, zeta p F a ≤ 1/2 := by
  refine ⟨depthSum F,?_⟩
  have z : zeta p F (depthSum F) = 0 := by
    apply sum_eq_zero
    intro c hc
    have le : c.j ≤ depthSum F := single_le_sum (f:=Digit.j) (by simp) hc
    simp [le]
  rw [z];norm_num

def freeze (p : ℕ) (F : Finset Digit) := Nat.find (enough p F)

theorem freeze_le (p : ℕ) (F : Finset Digit) : zeta p F (freeze p F) ≤ 1/2 :=
  Nat.find_spec (enough p F)

theorem geo_digit {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∑ i ∈ range j, (1:ℝ)/(p:ℝ)^(j-i) ≤ 1/((p:ℝ)-1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  induction j with
  | zero => simp only [range_zero,sum_empty];positivity
  | succ j ih =>
    rw [sum_range_succ]
    have eq : ∑ i ∈ range j, (1:ℝ)/(p:ℝ)^(j+1-i) =
        (∑ i ∈ range j, (1:ℝ)/(p:ℝ)^(j-i)) * (1/(p:ℝ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show j+1-i = (j-i)+1 by omega,pow_succ]
      ring
    rw [eq,show j+1-j = 1 by omega,pow_one]
    calc
      _ ≤ 1/((p:ℝ)-1) * (1/(p:ℝ)) + 1/p := by gcongr
      _ = _ := by field_simp;ring

theorem digit_bill {p : ℕ} (hp : p.Prime) (c : Digit) (a : ℕ) :
    ∑ i ∈ range a, ((i:ℝ)+1) * (if i < c.j then weight i p c else 0)
    ≤ c.j / ((p:ℝ)-1) := by
  have le : (range a).filter (fun i => i < c.j) ⊆ range c.j :=
    fun i h => mem_range.mpr (mem_filter.mp h).2
  calc
    _ = ∑ i ∈ (range a).filter (fun i => i < c.j), ((i:ℝ)+1) * weight i p c := by
      rw [sum_filter];simp [mul_ite]
    _ ≤ ∑ i ∈ (range a).filter (fun i => i < c.j), (c.j:ℝ) * weight i p c := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (by unfold weight;positivity)
      exact_mod_cast (show i+1 ≤ c.j from (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ range c.j, (c.j:ℝ) * weight i p c :=
      sum_le_sum_of_subset_of_nonneg le (by intros;unfold weight;positivity)
    _ = (c.j:ℝ) * ∑ i ∈ range c.j, (1:ℝ)/(p:ℝ)^(c.j-i) := by
      simp only [weight,scale,Nat.cast_pow,mul_sum]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (geo_digit hp c.j)
        (Nat.cast_nonneg (α:=ℝ) c.j)

theorem triangular (a : ℕ) :
    ∑ i ∈ range a, ((i:ℝ)+1)*(1/2) = (a:ℝ)*(a+1)/4 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,ih];push_cast;ring

theorem freeze_cost {p : ℕ} (hp : p.Prime) (F : Finset Digit) :
    (p:ℝ) * (freeze p F : ℝ)^2 ≤ 8 * depthSum F := by
  let a := freeze p F
  have h : (a:ℝ)^2 / 4 ≤ depthSum F / ((p:ℝ)-1) := by
    calc
      _ ≤ ∑ i ∈ range a, ((i:ℝ)+1)*(1/2) := by rw [triangular];nlinarith [Nat.cast_nonneg (α:=ℝ) a]
      _ ≤ ∑ i ∈ range a, ((i:ℝ)+1)*zeta p F i := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_of_lt (lt_of_not_ge (Nat.find_min (enough p F) (mem_range.mp hi)))
      _ = ∑ c ∈ F, ∑ i ∈ range a, ((i:ℝ)+1)*(if i < c.j then weight i p c else 0) := by
        simp only [zeta,mul_sum];rw [sum_comm]
      _ ≤ ∑ c ∈ F, c.j / ((p:ℝ)-1) := sum_le_sum (fun c _ => digit_bill hp c a)
      _ = _ := by simp only [depthSum,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)] at h
  change (p:ℝ) * (a:ℝ)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (a:ℝ))]

end
end WeightedGap
