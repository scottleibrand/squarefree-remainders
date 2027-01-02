import ShrinkWeighted
noncomputable section
open Real DeltaLimit Finset
namespace Shrink

private theorem first_dvd {m n a b c d : ℕ} (h : m.Coprime n)
    (ha : a ∈ m.divisors) (hd : d ∈ n.divisors) (e : a*b=c*d) : a ∣ c :=
  ((h.of_dvd_left (Nat.dvd_of_mem_divisors ha)).of_dvd_right
    (Nat.dvd_of_mem_divisors hd)).dvd_of_dvd_mul_right (e ▸ dvd_mul_right a b : a ∣ c*d)

theorem divisor_pairs {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n)
    (f : ℕ → ℝ) : ∑ d ∈ (m*n).divisors, f d =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a*b) := by
  let pairs := m.divisors ×ˢ n.divisors
  let mul : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have inj : Set.InjOn mul (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ x ⟨c,d⟩ y e
    obtain ⟨ha,hb⟩ := mem_product.mp x
    obtain ⟨hc,hd⟩ := mem_product.mp y
    change a*b=c*d at e
    have eq := Nat.dvd_antisymm (first_dvd h ha hd e) (first_dvd h hc hb e.symm)
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha) e)
  have eq : pairs.image mul = (m*n).divisors := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hi
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha)
        (Nat.dvd_of_mem_divisors hb),mul_ne_zero hm hn⟩
    · rw [card_image_of_injOn inj,h.card_divisors_mul,card_product]
  rw [← eq,sum_image inj,sum_product]

/-- Dropping a coprime factor contracts the normalized signal supremum.
This works for entire prime powers, including those in discarded bins. -/
theorem strip {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n)
    (b y : ℝ) {B : ℝ} (bd : ∀ t, |signal n b t| ≤ B) : |signal (m*n) b y| ≤ B := by
  have ht := tau_pos hm
  have eq : signal (m*n) b y =
      (tau m)⁻¹ * ∑ a ∈ m.divisors, signal n b (y-log a) := by
    have mul : tau (m*n) = tau m * tau n := by simp [tau,h.card_divisors_mul]
    simp_rw [signal_eq]
    rw [mul,mul_inv,divisor_pairs hm hn h,← mul_sum, mul_assoc]
    congr 2
    refine sum_congr rfl fun a ha => sum_congr rfl fun d hd => ?_
    have pa := Nat.pos_of_mem_divisors ha
    have pd := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sub_add_eq_sub_sub]
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [tau] using sum_le_card_nsmul m.divisors (fun a => |signal n b (y-log a)|)
    B (fun _ _ => bd _)

#print axioms divisor_pairs
#print axioms strip
end Shrink
