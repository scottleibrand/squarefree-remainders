import DyadicGap

/-! The common mean and strict separation of second moments hold for every fixed positive order. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

open Real

lemma mean_law (rp : 0 < r) : laws r id (8/π^2) (8/π^2) := by
  obtain ⟨a,b,law,c⟩ := exist id_good rp
  obtain ⟨l,u⟩ := limits c
  have e : Tendsto (lowerSeq r id) atTop (𝓝 (8/π^2)) := by
    apply expected_limit.congr'
    filter_upwards [eventually_ge_atTop 3] with n ge
    exact (finite_mean ge (common_cycle n) rp).symm
  have d : Tendsto (fun n => lowerSeq r id n - upperSeq r id n) atTop (𝓝 0) := by
    have z := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    apply (expected_limit.div_atTop z).congr'
    filter_upwards [eventually_ge_atTop 3] with n ge
    exact (means ge (common_cycle n) rp n).symm
  have ae := tendsto_nhds_unique l e
  have ab := sub_eq_zero.mp (tendsto_nhds_unique (l.sub u) d)
  rw [← ae,ab]
  rw [ab] at law
  exact law

theorem moments : firstTwo := by
  intro r rp
  obtain ⟨a,b,law,c⟩ := exist sq_good rp
  obtain ⟨l,u⟩ := limits c
  refine ⟨mean_law rp,a,b,law,?_⟩
  have e := ((expected_limit.pow 2).const_mul 3).div_const (512 * (4:ℝ)^r)
  exact le_of_tendsto_of_tendsto e (l.sub u) ((eventually_ge_atTop 3).mono
    (fun n ge => variance ge (common_cycle n) rp (by omega)))

#print axioms moments

end
end DyadicEdge
