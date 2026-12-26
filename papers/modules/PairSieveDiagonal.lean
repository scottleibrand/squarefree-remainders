import PairSieveMoment

/-! On each row the divisibility condition restricts the last
coordinate to one residue class modulo h. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section
variable {p h L K d e : ℕ} {v c t : ℤ}

private theorem same_residue (ad : weight h t v (c-d)) (ae : weight h t v (c-e)) :
    d ≡ e [MOD h] := by
  have dv : (h:ℤ) ∣ ((e:ℤ)-d)*v^2 := by
    have x := dvd_sub ad.2 ae.2
    convert x using 1
    ring
  rw [← Int.dvd_natAbs,Int.ofNat_dvd,Int.natAbs_mul,Int.natAbs_pow] at dv
  rw [Nat.modEq_iff_dvd,← Int.dvd_natAbs,Int.ofNat_dvd]
  exact (ad.1.symm.pow_right 2).dvd_of_dvd_mul_right dv

private theorem column (h K : ℕ) (t v c : ℤ) :
    ((range K).filter (fun d : ℕ => weight h t v (c-d))).card ≤ K/h+1 := by
  calc
    _ ≤ (range (K/h+1)).card := by
      apply card_le_card_of_injOn (fun d : ℕ => d/h)
      · intro d hd
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hd).1).le))
      · intro d hd e he eq
        have m : d % h = e % h :=
          same_residue (mem_filter.mp hd).2 (mem_filter.mp he).2
        simpa only [Nat.mod_add_div] using (congrArg₂ (·+·) m (congrArg (h*·) eq))
    _ = _ := card_range _

private theorem row (hp : 0 < h) (pr : p.Prime) (K : ℕ) (t v c : ℤ) :
    ∑ d ∈ range K, |term h p p t v (c-d)| ≤ (K:ℝ)/h+1 := by
  let D := (range K).filter (fun d : ℕ => weight h t v (c-d))
  calc
    _ ≤ ∑ _d ∈ D, (1:ℝ) := by
      unfold D
      rw [sum_filter]
      apply sum_le_sum
      intro d _
      unfold term
      split
      · rw [abs_mul]
        have b := quad_abs pr ((c-d)*v^2+t)
        exact (mul_le_mul b b (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [abs_zero]
    _ = (D.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ((K/h+1:ℕ):ℝ) := by exact_mod_cast column h K t v c
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_one]
      apply add_le_add_left
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self K h)

theorem diagonal (hp : 0 < h) (pr : p.Prime) (L K : ℕ) (t : ℤ) :
    |tent h p p t L K| ≤ (L:ℝ)*K*(L*(K/(h:ℝ)+1)) := by
  have step (a b : ℕ) :
      |∑ c ∈ range K, ∑ d ∈ range K, term h p p t ((a:ℤ)-b) ((c:ℤ)-d)| ≤
        (K:ℝ)*(K/(h:ℝ)+1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have bound (c : ℕ) (_ : c ∈ range K) :
        |∑ d ∈ range K, term h p p t ((a:ℤ)-b) ((c:ℤ)-d)| ≤ (K:ℝ)/h+1 :=
      (abs_sum_le_sum_abs _ _).trans (row hp pr K t _ _)
    exact (sum_le_sum bound).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  unfold tent
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun a _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun b _ => step a b))))
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end PairSieve
