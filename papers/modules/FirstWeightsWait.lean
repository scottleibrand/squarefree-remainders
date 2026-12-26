import FirstWeightsLift

/-! The limiting waiting probabilities agree for the finite models,
whole blocks and arbitrary prefixes. -/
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

open ZeroStatement (loss)

lemma near (lim : Tendsto (fun h => block h (waiting t)) atTop (𝓝 z)) (lb : 2 ≤ B) :
    prediction B t ≤ z ∧ z ≤ prediction B t + loss B := by
  constructor
  · exact le_of_forall_pos_le_add fun ε ep => ge_of_tendsto (lim.add_const ε)
      ((controls lb ep t).mono fun _ u => u.1)
  exact le_of_forall_pos_le_add fun ε ep => le_of_tendsto lim
    ((controls lb ep t).mono fun _ u => u.2)

lemma full (lim : Tendsto (fun h => block h (waiting t)) atTop (𝓝 z)) :
    Tendsto (firstN (waiting t)) atTop (𝓝 z) := by
  refine Stopping.grid (fun _ => NoHit.unit _) lim ?_
  intro d j _ lt
  refine Stopping.through lt (fun ε ep => ?_)
  obtain ⟨B,lb,x⟩ := (NoHit.small (half_pos ep)).exists
  obtain ⟨l,u⟩ := near lim lb
  refine ⟨fun h i => test B t (input h i),prediction B t,modulus B,?_,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [ep,x,u]
  · exact (close lb (half_pos ep) t).mono (fun _ v => v.trans (by linarith only [x]))
  rw [predict_eq]
  exact Eventually.of_forall fun w => Stopping.falling (test B t) B
    (fun _ => NoHit.unit _) (test_eq B t) lt w

lemma exists_block (t : ℕ) : ∃ z, Tendsto (fun h => block h (waiting t)) atTop (𝓝 z) := by
  refine DyadicEdge.converges _ (fun ε ep => ?_)
  obtain ⟨B,lb,l⟩ := (NoHit.small (half_pos ep)).exists
  refine ⟨prediction B t,?_⟩
  filter_upwards [controls lb (half_pos ep) t] with h c
  rw [abs_le]
  constructor <;> linarith only [l,c.1,c.2,ep]

lemma exists_weights : ∃ D, weights D := by
  choose D lim using exists_block
  refine ⟨D,fun t => ⟨?_,full (lim t),?_,?_,fun _ lb => near (lim t) lb⟩⟩
  · rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [NoHit.small ep] with B x
    obtain ⟨l,u⟩ := near (lim t) x.1
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [u,x.2]
  · exact ge_of_tendsto (lim t) (Eventually.of_forall fun h =>
      div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity))
  exact le_of_tendsto (lim t) (Eventually.of_forall fun h => by
    have hi := (DyadicEdge.in_avg (g:=fun i => waiting t (input h i))
      (show 0 < 2^h by positivity) (fun _ _ => NoHit.unit _)).2
    rw [avg,Nat.cast_pow,Nat.cast_ofNat] at hi
    exact hi)

lemma decreasing (ok : weights D) : Antitone D := by
  intro i j l
  refine le_of_tendsto_of_tendsto (ok j).1 (ok i).1 (Eventually.of_forall fun B => ?_)
  change prediction B j ≤ prediction B i
  rw [predict_eq,predict_eq,avg,avg]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases b : blocked B j x
  · rw [test,test,yes b,yes (show blocked B i x from fun e p le => b e p (le.trans l))]
  rw [test,no b]
  exact nn _

#print axioms exists_weights
#print axioms decreasing

end
end FirstWeights
