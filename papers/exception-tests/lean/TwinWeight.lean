import TwinRegular

/-! Cost of summing over the absolute product of a primitive direction.
Cauchy and the elementary divisor identity avoid real integration. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

lemma divisor_sum (H Z : ℕ) :
    ∑ m ∈ Icc 1 Z, H/m ≤ ∑ i ∈ Icc 1 H, i.divisors.card := by
  let S := (Icc 1 Z).sigma (fun m => Icc 1 (H/m))
  let T := (Icc 1 H).sigma Nat.divisors
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2*z.1,z.1⟩
  have maps : Set.MapsTo f ↑S ↑T := by
    intro x hx
    obtain ⟨h,g⟩ := mem_sigma.mp hx
    have a : 0 < x.1 := (mem_Icc.mp h).1
    have b : 0 < x.2 := (mem_Icc.mp g).1
    have c := Nat.mul_pos b a
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨c,(Nat.le_div_iff_mul_le a).mp (mem_Icc.mp g).2⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left ..,c.ne'⟩⟩
  have one : Set.InjOn f ↑S := by
    rintro ⟨m,u⟩ hm ⟨n,v⟩ _ e
    have a : 0 < m := (mem_Icc.mp (mem_sigma.mp hm).1).1
    have w : u*m = v*n := congrArg Sigma.fst e
    have l : m = n := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) e
    rw [← l] at w
    have t := Nat.eq_of_mul_eq_mul_right a w
    exact by rw [l,t]
  have d := card_le_card_of_injOn _ maps one
  simpa only [S,T,card_sigma,Nat.card_Icc,Nat.add_sub_cancel] using d

lemma divisor_weight (cap : tauCap H R) (Z : ℕ) :
    (∑ m ∈ Icc 1 Z, Nat.sqrt (H/m))^2 ≤ Z*(H*R) := by
  have d : ∑ m ∈ Icc 1 Z, Nat.sqrt (H/m)^2 ≤ H*R := by
    apply le_trans _ ((divisor_sum H Z).trans ?_)
    · exact sum_le_sum (fun i _ => by rw [sq];exact Nat.sqrt_le _)
    apply le_trans (b:=∑ _ ∈ Icc 1 H, R)
    · apply sum_le_sum
      intro i hi
      exact cap i (Nat.ne_of_gt (mem_Icc.mp hi).1) (mem_Icc.mp hi).2
    rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have e := sum_mul_sq_le_sq_mul_sq (Icc 1 Z) (fun _ => 1) (fun m => Nat.sqrt (H/m))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at e
  exact e.trans (Nat.mul_le_mul_left _ d)

end PairBound.Twins
