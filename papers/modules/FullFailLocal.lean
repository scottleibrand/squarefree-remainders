import FullFailCover
import SlopeProgression

/-! A small survival fraction can be forced in a subprogression of
any given progression containing an odd representative. -/
namespace FullScreen
open Filter Finset ShiftGap ShiftGap.Rankin ShiftGap.Envelope PowerStatement
open scoped Classical
noncomputable section

theorem subprogression (unb : ¬FullStatement.finiteMass) {d r : ℕ}
    (dp : 0 < d) (odd : Odd r) {τ : ℝ} (tp : 0 < τ) :
    ∃ D b : ℕ, 0 < D ∧ d ∣ D ∧ b ≡ r [MOD d] ∧
      ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] →
        Odd n ∧ 3 ≤ H n ∧ JointStatement.fraction 1 n < τ := by
  obtain ⟨s,m,hs,dis,low⟩ := outside unb (range (2*d+1)) tp
  have cop : Nat.Coprime (2*d) (modulus s) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have free : ¬ q ∣ 2*d := fun h => disjoint_left.mp dis
      (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by positivity) h))) hq
    exact (((hs q hq).1.coprime_iff_not_dvd.mpr free).symm).pow_right 2
  obtain ⟨b,br,bm⟩ := Nat.chineseRemainder cop r m
  obtain ⟨N,large⟩ := exists_nat_gt ((cycle s:ℝ)/(τ-fraction s m))
  have mp := mod_pos hs
  refine ⟨2*d*modulus s,b,by positivity,dvd_mul_of_dvd_left (dvd_mul_left d 2) _,
    br.of_dvd (dvd_mul_left d 2),?_⟩
  filter_upwards [eventually_gt_atTop (2^N),eventually_ge_atTop 9] with n big init eq
  obtain ⟨left,right⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr eq
  have h2 : n ≡ r [MOD 2] := (left.trans br).of_dvd (dvd_mul_right 2 d)
  have ord : Odd n := Nat.odd_iff.mpr (Eq.trans h2 (Nat.odd_iff.mp odd))
  refine ⟨ord,Nat.le_log_of_pow_le (by decide) (show 2^3 ≤ n by omega),?_⟩
  have ln : N ≤ length n := Nat.le_log_of_pow_le (by decide) (by omega)
  have cost := (div_lt_iff₀ (sub_pos.mpr low)).mp (large.trans_le (Nat.cast_le.mpr ln))
  have lp : 0 < length n := (legal_iff (i:=0)).mpr (by norm_num;omega)
  rw [Slope.single_fraction ord,div_lt_iff₀ (by exact_mod_cast lp : 0 < (length n:ℝ))]
  exact (success_le hs (right.trans bm)).trans_lt (by linarith only [cost])

#print axioms subprogression

end
end FullScreen
