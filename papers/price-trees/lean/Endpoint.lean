import PressureLimit

/-! The simple power bounds imply a height-independent estimate on every
finite root test, including prices that satisfy no tests on other roots. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {d : ℝ} {n : ℕ} {r : Word}

theorem benchmark_pos : 0 < blockExponent :=
  Achievable.first.1.trans Achievable.first.strict

theorem benchmark_le : blockExponent ≤ 1 := by
  apply finite_supremum.1.2
  intro d h
  obtain ⟨s,u,v,_⟩ := show ∃ s > d, s < 1 ∧ Achievable s from by
    obtain ⟨hd,α,i,p,L,H,X,f,u,v⟩ := h
    obtain ⟨_,_,_,G⟩ := L.current H hd f u v
    exact improve_finite_rates H X G L.finite
  exact (u.trans v).le

lemma ready_bound (a : Ready p n) :
    resetMass p n blockExponent ≤ 5^blockExponent/2 := by
  by_contra! v
  obtain ⟨s,u,_,w⟩ := a.achieves benchmark_pos v
  exact u.not_ge w.strict.le

theorem benchmark_sharp : LevelPacking blockExponent ((15:ℝ)^blockExponent/2) := by
  intro n r m p H o X
  have B : Block r n p := ⟨m,H,o,X⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (nodes_mem.mp m)
  obtain ⟨q,A,k⟩ := power_transfer (H.restrictPrice r) B.top benchmark_pos
  rw [hang_level,sum_hang]
  apply le_trans k
  apply (mul_le_mul_of_nonneg_left (ready_bound A) (by positivity : 0 ≤ (3:ℝ)^blockExponent)).trans_eq
  rw [←mul_div_assoc,←mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

theorem benchmarkPacking : LevelPacking blockExponent ((8:ℝ)^blockExponent) := by
  intro n r m p H o X
  apply (benchmark_sharp n r m p H o X).trans
  have h := transfer_enough benchmark_le
  rwa [←mul_div_assoc,←mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 5),
    show (3:ℝ)*5 = 15 by norm_num] at h

theorem PowerEstimates.uniform (Y : PowerEstimates d) :
    LevelPacking d ((15:ℝ)^d/2) := Y.identify ▸ benchmark_sharp

#print axioms benchmark_pos
#print axioms benchmark_le
#print axioms ready_bound
#print axioms benchmark_sharp
#print axioms benchmarkPacking
#print axioms PowerEstimates.uniform
end
end Ties
