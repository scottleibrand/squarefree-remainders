import TwinEuler

/-! Count the small terms of the double sieve. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


abbrev Index := Finset ℕ × Finset ℕ
def size (x : Index) := rad x.1*rad x.2
def head (P : Finset ℕ) (T : ℕ) := (pairs P).filter fun x => size x ≤ T
def tail (P : Finset ℕ) (T : ℕ) := (pairs P).filter fun x => ¬ size x ≤ T
def occurrences (X h : ℕ) (z : Index) := hits X h (rad z.1) (rad z.2)
def bias (X h : ℕ) (z : Index) := term X h z - X*weight h z.1 z.2

lemma member {z : Index} (w : z ∈ pairs P) : z.1 ⊆ P ∧ z.2 ⊆ P :=
  ⟨mem_powerset.mp (mem_product.mp w).1,mem_powerset.mp (mem_product.mp w).2⟩

lemma head_count (a : Primes P) (cap : tauCap T R) :
    (head P T).card ≤ T*R := by
  let key (z : Index) : (Σ _ : ℕ, ℕ) := ⟨size z,rad z.1⟩
  let S := (Icc 1 T).sigma Nat.divisors
  have maps : Set.MapsTo key ↑(head P T) ↑S := by
    intro z hz
    obtain ⟨e,d⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := member e
    have sp := Nat.mul_pos (a.sub u).pos (a.sub v).pos
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨sp,d⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,sp.ne'⟩⟩
  have one : Set.InjOn key ↑(head P T) := by
    intro x hx y hy e
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨f,g⟩ := mem_product.mp (mem_filter.mp hy).1
    have d : rad x.1 = rad y.1 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) e
    have w : rad x.1*rad x.2 = rad y.1*rad y.2 := congrArg Sigma.fst e
    rw [← d] at w
    exact Prod.ext (a.inj u f d)
      (a.inj v g (Nat.eq_of_mul_eq_mul_left (a.sub (mem_powerset.mp u)).pos w))
  apply (card_le_card_of_injOn key maps one).trans
  unfold S
  rw [card_sigma]
  apply le_trans (b:=∑ _ ∈ Icc 1 T, R)
  · exact sum_le_sum (fun n hn => cap n (by have := mem_Icc.mp hn;omega) (mem_Icc.mp hn).2)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

lemma abs_sign (A : Finset ℕ) : |sign A| = 1 := by simp [sign,abs_pow]

lemma abs_bias (X h : ℕ) (z : Index) :
    |bias X h z| = |((occurrences X h z).card:ℝ) - X*prob h z.1 z.2| := by
  have eq : bias X h z =
      sign z.1*sign z.2*(((occurrences X h z).card:ℝ) - X*prob h z.1 z.2) := by
    unfold bias term weight occurrences;ring
  rw [eq,abs_mul,abs_mul,abs_sign,abs_sign,one_mul,one_mul]

theorem head_error (a : Primes P) (cap : tauCap T R) (X h : ℕ) :
    |∑ z ∈ head P T, bias X h z| ≤ (T:ℝ)*R := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ ∈ head P T, (1:ℝ))
  · apply sum_le_sum
    intro z hz
    obtain ⟨u,v⟩ := member (mem_filter.mp hz).1
    rw [abs_bias]
    exact discrepancy (a.sub u) (a.sub v) X h
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast head_count a cap

end
end PairBound.Correlation
