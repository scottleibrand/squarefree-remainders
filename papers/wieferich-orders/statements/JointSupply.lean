import OrderGroups

/-! Packing many Wieferich rows of different orders into one geometric sum. -/
namespace FuturePair.Cooperate
open ShiftGap Finset Orders Strip Envelope
noncomputable section
set_option maxHeartbeats 1900000

variable {s u : Finset ℕ} {b r n x M : ℕ}

/-- Only the common multiple, not equality of the periods, is required. -/
theorem joint (pr : r.Prime) (mp : 0 < M) (cop : r.Coprime M)
    (rows : ∀ p ∈ u, Allowed p ∧ W p ∧ 2^b ≤ p ∧ r ∣ period p ∧ period p ∣ r*M) :
    2*b*u.card ≤ (r-1)*M := by
  obtain ⟨z,ez⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left M r)
  have individual (p : ℕ) (hp : p ∈ u) : p^2 ∣ z := by
    obtain ⟨allowed,w,_,rr,div⟩ := rows p hp
    have sep : p.Coprime (2^M-1) := by
      apply allowed.1.coprime_iff_not_dvd.mpr
      intro dvd
      have a : ord p ∣ M := ord_iff.mpr
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr dvd).symm
      rw [← Spread.Binary.period_eq ⟨allowed,w⟩] at a
      exact (pr.coprime_iff_not_dvd.mp cop) (rr.trans a)
    have divides := Reverse.square allowed div
    rw [ez] at divides
    exact (sep.pow_left 2).dvd_of_dvd_mul_left divides
  have all : modulus u ∣ z := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact sameClass (fun p hp => (rows p hp).1) (fun p hp =>
      Nat.modEq_zero_iff_dvd.mpr (individual p hp))
  have lo : 2^(2*b*u.card) ≤ modulus u := by
    rw [mul_comm 2 b,pow_mul,pow_mul,← prod_const]
    exact prod_le_prod (fun p hp => Nat.pow_le_pow_left (rows p hp).2.2.1 _)
  have zp : 0 < z := by
    have g : 1 < (2:ℕ)^(r*M) := one_lt_pow₀ (by decide) (mul_pos pr.pos mp).ne'
    by_contra! h
    rw [show z=0 by omega,mul_zero] at ez
    omega
  have low : 2^(M-1) ≤ (2:ℕ)^M-1 := by
    have h : 2^M = 2^(M-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel mp]
    have hh : 0 < (2:ℕ)^(M-1) := by positivity
    omega
  have hi := Nat.mul_le_mul low (lo.trans (Nat.le_of_dvd zp all))
  rw [← pow_add,← ez] at hi
  have gt : 0 < (2:ℕ)^(r*M) := pow_pos (by decide) _
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show (2:ℕ)^(M-1+2*b*u.card) < 2^(r*M) by omega)
  rw [Nat.sub_mul,one_mul]
  omega

theorem jointHoles (good : Good s) (cover : Covers s n) (pr : r.Prime)
    (singles : ∀ p ∈ u, ∃ a, alone s r n a p) (hx : hole s r n x)
    (extra : ∀ p ∈ u, W p ∧ 2^b ≤ p) :
    (2:ℝ)*b*u.card*fraction (rest s r) n ≤ ↑(r-1) := by
  obtain ⟨div,bound⟩ := concentration good cover pr singles hx
  have pos := cycle_pos (s:=rest s r) (fun p hp => good _ (mem_filter.mp hp).1)
  have cp : r.Coprime (cycle (rest s r)) := Nat.Coprime.prod_right (fun p hp =>
    pr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2)
  have cap : 2*b*u.card ≤ (r-1)*common u r := by
    apply joint pr (Nat.pos_of_dvd_of_pos div pos) (cp.of_dvd_right div)
    intro p hp
    obtain ⟨a,ha⟩ := singles p hp
    obtain ⟨mem,d⟩ := mem_filter.mp ha.1
    refine ⟨good p mem,(extra p hp).1,(extra p hp).2,d,?_⟩
    have l : period p / r ∣ common u r := dvd_lcm (f:=fun q => period q / r) hp
    simpa only [Nat.mul_div_cancel' d] using Nat.mul_dvd_mul_left r l
  have cast : (2:ℝ)*b*u.card ≤ ↑(r-1)*(common u r:ℝ) := by exact_mod_cast cap
  apply (mul_le_mul_of_nonneg_right cast (frac_nn _ _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) bound

#print axioms joint
#print axioms jointHoles
end
end FuturePair.Cooperate
