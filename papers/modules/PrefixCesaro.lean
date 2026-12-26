import PrefixStop

/-! Turning complete-block averages into cumulative averages preserves the limit. A persistent contrast with an initial fraction forbids a density. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

lemma full (z0 : Tendsto (fun h => block h g) atTop (𝓝 z)) :
    Tendsto (fun h : ℕ => firstN g (2^h)) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds] at z0 ⊢
  intro ε ep
  obtain ⟨N,l⟩ := eventually_atTop.mp (z0 _ (half_pos ep))
  let D := |firstN g (2^N) - z|
  have recur (j : ℕ) : |firstN g (2^(N+j))-z| ≤ ε/2 + D/(2:ℝ)^j := by
    induction j with
    | zero => rw [Nat.add_zero,pow_zero,div_one];exact le_add_of_nonneg_left (half_pos ep).le
    | succ j ih =>
      have t := l (N+j) (by omega)
      rw [Real.dist_eq] at t
      have y := (abs_add_le ..).trans (add_le_add ih t.le)
      rw [← Nat.add_assoc,Stopping.next,show (firstN g (2^(N+j))+block (N+j) g)/2-z=
        ((firstN g (2^(N+j))-z)+(block (N+j) g-z))/2 by ring,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ, div_mul_eq_div_div]
      linarith only [y]
  obtain ⟨M,c⟩ := eventually_atTop.mp (NoHit.powDecay D (half_pos ep))
  filter_upwards [eventually_ge_atTop (N+M)] with h b
  rw [Real.dist_eq,show h = N+(h-N) by omega]
  exact (recur _).trans_lt (by linarith only [c (h-N) (by omega)])

lemma pair (z0 : Tendsto (fun h => block h g) atTop (𝓝 z))
    (a0 : Tendsto (fun h => front d h g) atTop (𝓝 a)) : twoStops g d a z := by
  have f := full z0
  refine ⟨f,?_⟩
  apply Tendsto.congr' _ (((f.const_mul ((2:ℝ)^d)).add a0).div_const ((2:ℝ)^d+1))
  filter_upwards [eventually_ge_atTop d] with h m
  exact (midway g m).symm

lemma incompatible (c : twoStops g d a z) (p : z < a) : ¬hasMean g := by
  rintro ⟨y,t⟩
  have big : Tendsto (fun h : ℕ => (2:ℕ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have b : Tendsto (mid d) atTop atTop :=
    tendsto_atTop_mono (fun h => Nat.le_add_right ..) big
  have u := tendsto_nhds_unique c.1 (t.comp big)
  have v := tendsto_nhds_unique c.2 (t.comp b)
  have e := (div_eq_iff (by positivity : (2:ℝ)^d+1 ≠ 0)).mp (v.trans u.symm)
  linarith only [p,e]

#print axioms pair
#print axioms incompatible

end
end Stopping
