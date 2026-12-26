import FirstWeightsInfinite

/-! Both endpoints of the cluster interval follow from the waiting
probabilities, with explicit control of every series truncation. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}


lemma tail (ok : weights D) (one : NoHit.bracketed 1 a z) (zero : NoHit.bracketed 0 v b)
    (m : ℕ) :
    a / (2:ℝ)^m ≤ b - partialMean D m ∧
    b - partialMean D m ≤ D (m+1) / (2:ℝ)^m ∧
    D (m+1) / (2:ℝ)^m ≤ 1 / (2:ℝ)^m := by
  have p := (partial_limit ok m).const_sub b
  have l := p.add (PrimeLaw.small.div_const ((2:ℝ)^m))
  have u := PrimeLaw.small.const_add (D (m+1)/(2:ℝ)^m)
  rw [zero_div,add_zero] at l
  rw [add_zero] at u
  exact ⟨ge_of_tendsto l ((eventually_ge_atTop 2).mono fun _ lb =>
      (finite_tail ok one zero m lb).1),
    le_of_tendsto_of_tendsto p u ((eventually_ge_atTop 2).mono fun _ lb =>
      (finite_tail ok one zero m lb).2),
    div_le_div_of_nonneg_right (ok _).2.2.2.1 (by positivity)⟩

lemma series (ok : weights D) (one : NoHit.bracketed 1 a z) (zero : NoHit.bracketed 0 v b)
    (nonneg : 0 ≤ a) : HasSum (fun j : ℕ => D (j+1)/(2:ℝ)^(j+1)) b := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => div_nonneg (ok _).2.2.1 (by positivity)),
    Metric.tendsto_nhds]
  intro ε ep
  filter_upwards [NoHit.powDecay 1 ep] with m e
  obtain ⟨l,u,h⟩ := tail ok one zero m
  have q : 0 ≤ b-partialMean D m := (div_nonneg nonneg (by positivity)).trans l
  change dist (partialMean D m) b < ε
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg q]
  exact (u.trans h).trans_lt e

theorem answer : FirstWeightsStatement.conclusion := by
  obtain ⟨D,ok⟩ := exists_weights
  obtain ⟨v,b,hv,hb,zero⟩ := NoHit.exists_limits 0
  obtain ⟨a,z,ha,hz,one⟩ := NoHit.exists_limits 1
  have pos : 0 ≤ a := ge_of_tendsto ha (Eventually.of_forall
    (fun h => div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity)))
  refine ⟨fun B T _ => finite B T,D,a,b,ok,decreasing ok,goes ok one,
    (Stopping.fail_pair ha hz one).1,(NoHit.finite_iff one).trans NoHit.one,
    series ok one zero pos,tail ok one zero,?_⟩
  obtain ⟨u,_,l,_,low,high,cl⟩ := FirstOneStatement.result
  rw [tendsto_nhds_unique l (Stopping.fail_pair hv hb zero).2.1.1] at low high cl
  exact ⟨low,high,cl⟩

#print axioms tail
#print axioms series
#print axioms answer

end
end FirstWeights
