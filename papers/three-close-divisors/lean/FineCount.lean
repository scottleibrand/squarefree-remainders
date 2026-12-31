import FineVolume
namespace TripleCount.Endpoint
open Real Filter TripleBend
noncomputable section
variable {v A : ℝ}

theorem lowerInteger (h : RootRate v) (ha : 1 < A) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, exp (target v N - 20*(1-leadingCost v)*log (L N) - C)
      ≤ ((exceptions A N).card:ℝ) := by
  obtain ⟨D,cells⟩ := Fine.cells h.range h.eq ha
  refine ⟨D + log 4 + 12,?_⟩
  filter_upwards [cells,lLimit.eventually lowerMesh,lLimit.eventually (eventually_ge_atTop 0),
    logLimit.eventually (eventually_ge_atTop (128*A)),eventually_ge_atTop 2]
    with N hl hm hL hn hn2
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have pl : 0 < log N := by linarith
  obtain ⟨a,b,r,F,mesh,ok,lo⟩ := hl
  have j := (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (N:ℝ)/(4*log N))).trans
    (hm mesh ha hn2 hn F ok)
  have d : 12/exp (L N) ≤ 12 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [one_le_exp_iff.mpr hL]
  apply le_of_mul_le_mul_left _ (exp_pos (12 / exp (L N)))
  apply le_trans _ j
  rw [← exp_add,show (N:ℝ)/(4*log N) * (log N * exp (-Fine.cost v N - D)) =
    exp (log N - log 4 + (-Fine.cost v N - D)) by
      rw [exp_add,exp_sub (log N) (log 4),exp_log pn,exp_log (by norm_num : (0:ℝ)<4)];field_simp]
  rw [exp_le_exp,targetNat,Fine.cost,Fine.base]
  linarith only [d]

theorem fineLower (h : RootRate v) (ha : 1 < A) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, exp (target v x - 20*(1-leadingCost v)*log (log (time x)) - C)
      ≤ count A x := by
  obtain ⟨C,cut⟩ := lowerInteger h ha
  have f : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨loss v + C,?_⟩
  filter_upwards [f.eventually cut,f.eventually (lLimit.eventually (eventually_gt_atTop 0)),
    floorCost h] with x b p u
  refine le_trans (exp_le_exp.mpr ?_) b
  have q := log_le_log (show 0 < L ⌊x⌋₊ from p) u.1
  have q' := mul_le_mul_of_nonneg_left q (show 0 ≤ 1-leadingCost v by
    linarith only [(coefficients h).2.1])
  linarith only [q',(abs_le.mp u.2).2]
end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.lowerInteger
#print axioms TripleCount.Endpoint.fineLower
