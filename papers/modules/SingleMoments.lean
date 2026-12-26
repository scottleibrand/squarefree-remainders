import SingleStatistics

/-! The first moment is stable for arbitrary stopping points. The second moment oscillates for every fixed positive number of omissions. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open Real

lemma mean_finite (ge : 3 ≤ B) (T : ℕ) :
    lowerModel B T 0 id - upperModel B T 0 m id = expected B / 2^m := by
  have z (i : ℕ) : DyadicEdge.loss B T 0 id i = 0 := by
    rw [DyadicEdge.loss,DyadicEdge.same _ _ _ (by omega),sub_self,zero_div]
  rw [difference]
  simp only [z,sum_const_zero,add_zero,first ge]

lemma mean_zero : laws 0 id (8/π^2) (8/π^2) := by
  obtain ⟨a,b,v,c⟩ := all_laws id_good 0
  obtain ⟨l,u⟩ := DyadicEdge.limits c
  have e : Tendsto (lowerSeq 0 id) atTop (𝓝 (8/π^2)) := by
    apply expected_limit.congr'
    filter_upwards [eventually_ge_atTop 3] with n ge
    exact (first ge _).symm
  have d : Tendsto (fun n => lowerSeq 0 id n - upperSeq 0 id n) atTop (𝓝 0) := by
    have z := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    apply (expected_limit.div_atTop z).congr'
    filter_upwards [eventually_ge_atTop 3] with n ge
    exact (mean_finite ge (modulus n).totient).symm
  have ae := tendsto_nhds_unique l e
  have ab := sub_eq_zero.mp (tendsto_nhds_unique (l.sub u) d)
  rw [← ae,ab]
  rw [ab] at v
  exact v

lemma stats_of (r : ℕ) (ok : DyadicLaw.good f R) (law : laws r f a z) :
    DyadicEdge.control r f R a z := by
  obtain ⟨x,y,v,c⟩ := all_laws ok r
  rwa [tendsto_nhds_unique law.1 v.1,tendsto_nhds_unique law.2 v.2]

lemma separated (r : ℕ) : ∃ x y, laws r sq x y ∧
    (if r=0 then 9 else 3)*(8/π^2)^2 / (512*4^r) ≤ x-y := by
  rcases Nat.eq_zero_or_pos r with rfl|p
  · obtain ⟨a,b,v,c⟩ := all_laws sq_good 0
    obtain ⟨l,u⟩ := DyadicEdge.limits c
    refine ⟨a,b,v,?_⟩
    rw [ite_eq_left rfl,pow_zero,mul_one]
    have e := ((expected_limit.pow 2).const_mul 9).div_const 512
    exact le_of_tendsto_of_tendsto e (l.sub u) ((eventually_ge_atTop 3).mono
      (fun n ge => strict_variance ge (common_cycle n) (by omega)))
  rw [ite_eq_right p.ne']
  exact (DyadicEdge.moments r p).2

theorem moments : SingleStatement.moments := by
  intro r
  have v : laws r id (8/π^2) (8/π^2) := by
    rcases Nat.eq_zero_or_pos r with rfl|p
    · exact mean_zero
    exact mean_law p
  have c := stats_of r id_good v
  obtain ⟨x,y,j,h⟩ := separated r
  have s := pair_any sq_good j (stats_of r sq_good j)
  have p : y < x := by
    have l : 0 < (if r=0 then (9:ℝ) else 3) := by split <;> norm_num
    refine sub_pos.mp (lt_of_lt_of_le ?_ h)
    exact div_pos (mul_pos l (by positivity)) (by positivity)
  refine ⟨lower_any id_good v c,mean_any v c,v,⟨x,y,j,s,?_⟩,incompatible s p⟩
  by_cases z : r = 0
  · rw [ite_eq_left z,mul_div_assoc] at h
    rw [ite_eq_left z,mul_div_assoc]
    linarith only [h]
  rw [ite_eq_right z,mul_div_assoc] at h
  rw [ite_eq_right z,one_mul]
  linarith only [h]

#print axioms moments

end
end SingleOmission
