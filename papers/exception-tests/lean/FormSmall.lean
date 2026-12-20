import FormBuckets

/-! The numerical estimates entering one step of the real partition. -/
namespace Binary

variable {F G : Fn} {d w B M : ℕ} {v x z : Vec}

theorem shrink (e : v.2^d*F x = F v*x.2^d + wedge v x*G x)
    (h : w*(F v).natAbs ≤ B) (k : w*(F x).natAbs ≤ B)
    (small : x.2.natAbs ≤ v.2.natAbs) (min : M ≤ (wedge v x).natAbs) :
    w*M*(G x).natAbs ≤ 2*B*v.2.natAbs^d := by
  have eq := eq_sub_of_add_eq' e.symm
  have t := Int.natAbs_sub_le (v.2^d*F x) (F v*x.2^d)
  rw [← eq] at t
  simp only [Int.natAbs_mul,Int.natAbs_pow] at t
  calc
    _ ≤ w*((wedge v x).natAbs*(G x).natAbs) := by rw [mul_assoc]; gcongr
    _ ≤ w*(v.2.natAbs^d*(F x).natAbs+(F v).natAbs*x.2.natAbs^d) := Nat.mul_le_mul_left _ t
    _ = w*(F x).natAbs*v.2.natAbs^d + w*(F v).natAbs*x.2.natAbs^d := by ring
    _ ≤ B*v.2.natAbs^d+B*v.2.natAbs^d := Nat.add_le_add
        (Nat.mul_le_mul_right _ k) (Nat.mul_le_mul h (Nat.pow_le_pow_left small _))
    _ = _ := by ring

lemma narrow_pow {a b d : ℕ} (dp : 0 < d) (le : 4*a ≤ b) :
    4*a^d ≤ b^d := by
  have r := Nat.pow_le_pow_left le d
  rw [mul_pow] at r
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow dp.ne' 4)).trans r

theorem tight (dp : 0 < d) (vp : 0 < v.2)
    (e : v.2^d*F z = F v*z.2^d + wedge v z*G z)
    (h : w*(F v).natAbs ≤ B) (sz : 4*z.2.natAbs ≤ v.2.natAbs)
    (t : wedge v z = 0 ∨
      (8*(wedge v z).natAbs ≤ M ∧ w*M*(G z).natAbs ≤ 2*B*v.2.natAbs^d)) :
    2*w*(F z).natAbs ≤ B := by
  have a : 4*w*((F v).natAbs*z.2.natAbs^d) ≤ B*v.2.natAbs^d := by
    apply le_trans _ (Nat.mul_le_mul h (narrow_pow dp sz))
    exact le_of_eq (by ring)
  have b : 4*w*((wedge v z).natAbs*(G z).natAbs) ≤ B*v.2.natAbs^d := by
    rcases t with r|⟨u,k⟩
    · simp [r]
    have l : 2*(4*w*((wedge v z).natAbs*(G z).natAbs)) ≤ 2*B*v.2.natAbs^d := by
      rw [show 2*(4*w*((wedge v z).natAbs*(G z).natAbs)) =
        w*(8*(wedge v z).natAbs)*(G z).natAbs by ring]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)).trans k
    rw [mul_assoc 2] at l
    omega
  have l := Int.natAbs_add_le (F v*z.2^d) (wedge v z*G z)
  rw [← e] at l
  simp only [Int.natAbs_mul,Int.natAbs_pow] at l
  have r : 4*w*(v.2.natAbs^d*(F z).natAbs) ≤ 2*(B*v.2.natAbs^d) := by
    apply (Nat.mul_le_mul_left _ l).trans
    rw [mul_add,two_mul]
    exact Nat.add_le_add a b
  have bp := Int.natAbs_pos.mpr vp.ne'
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*v.2.natAbs^d)
  convert r using 1 <;> ring

end Binary
