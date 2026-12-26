import PlusAverage
import JointRelative

/-! Join the subtraction estimate to the addition estimate. Only a
constant number of positions at each end needs to be excluded. -/
namespace PlusRow
open Representation Real Filter
open scoped Classical
noncomputable section
variable {η : ℝ}

def badOdd (K : ℕ) (η : ℝ) (n : ℕ) := Odd n ∧ ∃ k ≥ K, let H := Nat.log 2 n
    k+K ≤ H ∧ ¬JointCounts.accurate η H k n

theorem two_sides (ep : 0 < η) : ∃ K : ℕ, 1 < K ∧ negligible (badOdd K η) := by
  let u := min (1/2:ℝ) (η/6)
  have up : 0 < u := by unfold u;positivity
  have sm : u ≤ 1/2 := min_le_left ..
  have ue : 6*u ≤ η := by linarith only [show u ≤ η/6 from min_le_right ..]
  obtain ⟨B,δ,dp,m,l⟩ := limit up
  obtain ⟨D,good⟩ := eventually_atTop.mp (l m le_rfl)
  let j := m+1
  obtain ⟨c,g⟩ := exists_nat_gt ((j:ℝ)/u)
  have cp : 0 < c := by
    exact_mod_cast (by positivity : 0 < (j:ℝ)/u).trans g
  obtain ⟨C,t⟩ := exists_nat_gt (2*(j:ℝ)/u)
  obtain ⟨J,_,E,small,old⟩ := JointCounts.all_odd c cp ep
  let K := J+D+j+C+2
  refine ⟨K,by unfold K;omega,PowerCounts.combine (N:=0) small (sparse dp up B m) ?_⟩
  rintro n _ ⟨odd,k,hk,le,bad⟩
  by_cases ex : E n
  · exact Or.inl ex
  let H := Nat.log 2 n
  have kl : k+j < H := by change k+K ≤ H at le;unfold K at le;omega
  by_cases low : H ≤ c*(H-k)
  · exact False.elim (bad (old n odd ex k (by unfold K at hk;omega) (by omega) low))
  right
  by_contra few
  have a : (j:ℝ)*((H:ℝ)-k) ≤ u*H := by
    have le : (c:ℝ)*((H:ℝ)-k) ≤ H := by
      rw [← Nat.cast_sub (by omega : k ≤ H)]
      exact_mod_cast (lt_of_not_ge low).le
    have b := (div_lt_iff₀ up).mp g
    have f : 0 ≤ (H:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast show k ≤ H by omega)
    exact (mul_le_mul_of_nonneg_right b.le f).trans
      (by rw [mul_comm (c:ℝ) u,mul_assoc];exact mul_le_mul_of_nonneg_left le up.le)
  have b : 2*(j:ℝ) ≤ u*((H:ℝ)-k-j) := by
    rw [mul_comm u,← div_le_iff₀ up]
    refine t.le.trans ?_
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    exact_mod_cast (show C+j+k ≤ H by change k+K ≤ H at le; unfold K at le;omega)
  have ok : near B δ u H m := good H (by unfold K at hk;omega)
  obtain ⟨pos,cost⟩ := close odd rfl kl up sm ok a b few
  exact bad ⟨pos,cost.trans ue⟩

#print axioms two_sides
end
end PlusRow
