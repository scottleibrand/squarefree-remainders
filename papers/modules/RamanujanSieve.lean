import RamanujanAP

/-! A simple explicit upper sieve for primes in a congruence class.
For a cutoff R the error R^4 is sufficient for the application. -/
namespace ShortSieve
open Finset
noncomputable section

def basis (d n : ℕ) := (mu d / (d:ℝ)) * ram d n
def weight (S : Finset ℕ) (n : ℕ) := ∑ d ∈ S, basis d n
def mass (S : Finset ℕ) : ℝ := ∑ d ∈ S, 1/(d:ℝ)

def Good (S : Finset ℕ) (R D : ℕ) := ∀ d ∈ S,
  (0 < d ∧ d ≤ R) ∧ Squarefree d ∧ D.Coprime d

theorem weight_prime {S : Finset ℕ} {R D n : ℕ} (h : Good S R D)
    (prime : n.Prime) (lt : R < n) : weight S n = mass S := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨⟨lo,hi⟩,sf,_⟩ := h d hd
  rw [basis,ram_prime lo prime (hi.trans_lt lt),div_mul_eq_mul_div,← pow_two,sq_mu sf]

theorem basis_error {R D d e : ℕ} (X a : ℕ) (hD : 0 < D)
    (hd : 0 < d ∧ d ≤ R) (he : 0 < e ∧ e ≤ R) (co : D.Coprime d) (co' : D.Coprime e) :
    ∑ n ∈ prog X D a, basis d n * basis e n ≤
      (X/(D:ℝ)) * (if d = e then 1/(d:ℝ) else 0) + (R:ℝ)^2 := by
  let c := mu d / (d:ℝ) * (mu e / (e:ℝ))
  let N : ℝ := X/(D:ℝ)
  let E : ℝ := if d = e then (d.totient:ℝ) else 0
  let W := ∑ n ∈ prog X D a, ram d n * ram e n
  have bd : |W - N*E| ≤ ((d:ℝ)*e)^2 := correlation X a hD hd.1 he.1 co co'
  have dp := hd.1
  have ep := he.1
  have absC : |c| ≤ 1/((d:ℝ)*e) := by
    unfold c
    rw [div_mul_div_comm,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)*e)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (abs_mu _) (abs_mu _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (by positivity)
  have err : c*(W-N*E) ≤ (R:ℝ)^2 := by
    calc
      _ ≤ |c*(W-N*E)| := le_abs_self _
      _ = |c| * |W-N*E| := abs_mul _ _
      _ ≤ 1/((d:ℝ)*e) * ((d:ℝ)*e)^2 := mul_le_mul absC bd (abs_nonneg _) (by positivity)
      _ = (d:ℝ)*e := by field_simp
      _ ≤ _ := by rw [pow_two];gcongr <;> first | exact hd.2 | exact he.2
  have main : c*E ≤ (if d = e then 1/(d:ℝ) else 0) := by
    unfold E
    split
    next eq =>
      have h : c ≤ 1/((d:ℝ)*e) := (le_abs_self _).trans absC
      rw [← eq] at h
      calc
        _ ≤ 1/((d:ℝ)*d) * d := mul_le_mul h (by exact_mod_cast Nat.totient_le d)
          (by positivity) (by positivity)
        _ = _ := by field_simp
    simp
  calc
    _ = c * W := by
      unfold W c
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      unfold basis
      ring
    _ = N*(c*E) + c*(W-N*E) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left main (by unfold N;positivity)) err

theorem mean_square {R D : ℕ} (X a : ℕ) (hD : 0 < D)
    {S : Finset ℕ} (h : Good S R D) :
    ∑ n ∈ prog X D a, (weight S n)^2 ≤ X/(D:ℝ)*mass S + (R:ℝ)^4 := by
  have sub : S ⊆ Ioc 0 R := fun d hd => mem_Ioc.mpr (h d hd).1
  have sc : S.card ≤ R := by simpa using card_le_card sub
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ prog X D a, basis d n * basis e n := by
      simp only [weight,pow_two,sum_mul]
      simp only [mul_sum]
      exact swap_three _
    _ ≤ ∑ d ∈ S, ∑ e ∈ S,
        ((X/(D:ℝ)) * (if d = e then 1/(d:ℝ) else 0) + (R:ℝ)^2) :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he =>
        basis_error X a hD (h d hd).1 (h e he).1 (h d hd).2.2 (h e he).2.2))
    _ = X/(D:ℝ)*mass S + S.card*((S.card:ℝ)*(R:ℝ)^2) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      congr 2
      apply sum_congr rfl
      intro d hd
      exact sum_ite_eq_of_mem S d (fun _ => 1/(d:ℝ)) hd
    _ ≤ _ := by
      have le : (S.card:ℝ) ≤ R := by exact_mod_cast sc
      apply add_le_add le_rfl
      exact (mul_le_mul le (mul_le_mul_of_nonneg_right le (sq_nonneg _))
        (by positivity) (by positivity)).trans_eq (by ring)

theorem sieved {R D X : ℕ} (a : ℕ) (hD : 0 < D) {S : Finset ℕ} (h : Good S R D)
    {V : Finset ℕ} (inClass : ∀ n ∈ V, n ∈ prog X D a) (pr : ∀ n ∈ V, n.Prime)
    (hm : 1 ≤ mass S) :
    (V.card:ℝ) ≤ R + (X/(D:ℝ))/mass S + (R:ℝ)^4 := by
  let A := V.filter (fun n => n ≤ R)
  let B := V.filter (fun n => ¬ n ≤ R)
  have small : A ⊆ Ioc 0 R := by
    intro n hn
    obtain ⟨mem,bd⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(pr _ mem).pos,bd⟩
  have sc : A.card ≤ R := by simpa using card_le_card small
  have big : (B.card:ℝ)*mass S ^ 2 ≤ X/(D:ℝ)*mass S + (R:ℝ)^4 := by
    calc
      _ = ∑ _n ∈ B, mass S ^ 2 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ n ∈ B, weight S n ^ 2 := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨mem,bd⟩ := mem_filter.mp hn
        rw [weight_prime h (pr n mem) (lt_of_not_ge bd)]
      _ ≤ ∑ n ∈ prog X D a, weight S n ^ 2 := sum_le_sum_of_subset_of_nonneg
        (fun n hn => inClass n (mem_filter.mp hn).1) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := mean_square X a hD h
  have mp : 0 < mass S := zero_lt_one.trans_le hm
  have rel : (B.card:ℝ) ≤ (X/(D:ℝ))/mass S + (R:ℝ)^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos mp 2)
    apply big.trans
    rw [add_mul]
    apply add_le_add
    · exact le_of_eq (by field_simp)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
  have splitV : A.card + B.card = V.card := card_filter_add_card_filter_not ..
  rw [← splitV,Nat.cast_add,add_assoc]
  exact add_le_add (by exact_mod_cast sc) rel

end
end ShortSieve
