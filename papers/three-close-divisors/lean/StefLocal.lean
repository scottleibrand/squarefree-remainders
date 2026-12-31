import StefNormalize
namespace StefPrime.Compare
open Real MeasureTheory StefGeom StefOrder Filter Topology
noncomputable section

lemma segment_slope {t C j : ℝ} {v : ℝ → ℝ} (D : Segment ℝ (law (exp t)))
    (c : 0 < C) (step : ∀ h > 0,
      v (t+h) - v t + h*j = C*(D.B h-D.B 0)) :
    ∀ r : ℝ, -j < r → ∃ᶠ z in 𝓝[>] t, slope v t z < r := by
  have : IsProbabilityMeasure (law (exp t)) := prob (exp_pos _)
  intro r hr
  have add : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Continuous (fun z : ℝ => t+z) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right t hh
  have q := D.slopeBound ((r+j)/C) (div_pos (by linarith) c)
  intro no
  obtain ⟨h,nh,hh,hh'⟩ := ((add.eventually no).and (q.and eventually_mem_nhdsWithin)).exists
  have hp : 0 < h := hh'
  apply nh
  rw [slope_def_field,add_sub_cancel_left,div_lt_iff₀ hp]
  have k := (div_lt_iff₀ hp).mp hh
  rw [div_mul_eq_mul_div,lt_div_iff₀ c] at k
  nlinarith only [k,step h hp]

def post (F : Test) (L t : ℝ) (Z : Set ℝ) (x : ℝ) :=
  normal F L t Z * jumped Z (exp t) (mark F (log L-t) (state Z t) Z) x

variable {F : Test} {L t w : ℝ} {Z : Set ℝ}

set_option maxHeartbeats 800000 in
theorem raw_slope (sf : Soft F) (ht : t < log L)
    (hz : IsCompact Z) (hw : 0 < length Z) :
    Integrable (post F L t Z) (law (exp t)) ∧ (∀ x, 0 ≤ post F L t Z x) ∧
    ∀ r : ℝ, -(∫ x, post F L t Z x ∂law (exp t)) < r →
      ∃ᶠ z in 𝓝[>] t, slope (fun k => raw F L k Z) t z < r := by
  let s := log L-t
  let y := state Z t
  let m := mark F s y Z
  let j := ∫ x, jumped Z (exp t) m x ∂law (exp t)
  let I := fun h : ℝ => h*j
  have h0 := exp_pos t
  have hs : 0 < s := sub_pos.mpr ht
  have w0 := mark_pos sf s y Z
  have w1 := mark_upper sf hz hw s y
  obtain ⟨iv,ij⟩ := intJumps hz hw h0 (mark_meas sf hz _ _) w0 w1
  have hj : Tendsto (fun u => I u/u) (𝓝[>] (0:ℝ)) (𝓝 j) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    rw [show I u = u*j from rfl,mul_div_cancel_left₀ j (ne_of_gt (show 0 < u from hu))]
  have b := base_bounds sf s y
  let D := segment hz hw h0 m (move F s y 0) (move F s y (log 3)) I (base F s y)
    w1 w0 (intLoss hz hw h0) (intNext hz h0) iv b.1 b.2
    (move_limit sf s y) hj (split_move sf hs hw t)
  have n := norm_pos sf L t Z
  refine ⟨ij.const_mul _,fun x => mul_nonneg n.le (mul_nonneg
    (jumpBounds hz hw w0 w1 x).1 (add_nonneg zero_le_one
      (mul_nonneg (by norm_num) (nextNN Z h0 x)))),?_⟩
  refine segment_slope D n ?_
  intro h hp
  change raw F L (t+h) Z - raw F L t Z +
    h * (∫ x, normal F L t Z * jumped Z (exp t) m x ∂law (exp t)) = _
  rw [integral_const_mul,raw_move sf,raw_base sf]
  simp only [Segment.B,ite_eq_right hp.ne',ite_true]
  change _ = normal F L t Z * ((1+2/5*(moment Z/(exp t)^3)*exp (-3*h))*
      move F s y 0 h + h*j - (1+2/5*(moment Z/(exp t)^3))*base F s y)
  unfold j m s y
  ring

lemma post_bound (sf : Soft F) (hw : 0 < w) (L t : ℝ)
    (S : Finset ℕ) (f : Grid) {i : ℕ} (hi : i ∉ S) (z : ℝ) :
    score F w L t (insert i S) (Function.update f i |z|) ≤ post F L t (zone w S f) z := by
  have hz := zone_compact w S f
  have h := zone_positive hw S f
  unfold score
  split_ifs with live
  · have m := zone_hit hw hi z live
    have e : addLabel (zone w S f) |z| = addLabel (zone w S f) z := by
      rcases le_total 0 z with p|p
      · rw [abs_of_nonneg p]
      rw [abs_of_nonpos p]
      ext x
      simp [addLabel,or_comm]
    rw [zone_insert w hi,e,raw_jump sf hz h _ _ _ m]
    exact le_rfl
  refine mul_nonneg (norm_pos sf _ _ _).le (mul_nonneg ?_ (add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (nextNN _ (exp_pos _) _))))
  exact (jumpBounds hz h (mark_pos sf _ _ _) (mark_upper sf hz h _ _) _).1

theorem localTest (sf : Soft F) (hw : 0 < w) (hl : 0 < L) :
    LocalTest L w (score F w L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s _ S f
    unfold score;split
    · exact (raw_pos sf _ _ _).le
    exact le_rfl
  · intro S f h
    simp only [score,ite_eq_left h]
    exact (raw_cont sf _ _).continuousOn
  · intro S f h
    simp only [score,ite_eq_left h]
    exact raw_end sf hl (zone_compact _ _ _) (zone_positive hw _ _)
  intro S f h t ht
  obtain ⟨i,n,d⟩ := raw_slope sf ht.2 (zone_compact w S f) (zone_positive hw _ _)
  refine ⟨_,i,n,fun _ hi z _ _ => post_bound sf hw _ _ _ _ hi z,?_⟩
  simpa only [score,ite_eq_left h] using d

theorem fromSoft (sf : Soft F) : BoxBound := by
  apply boxes_of_integral
  intro w hw
  obtain ⟨C,hc,v⟩ := initial sf w
  refine ⟨C,hc,?_⟩
  filter_upwards [v,eventually_gt_atTop 0] with L k hl
  exact ⟨_,localTest sf hw hl,k⟩
end
end StefPrime.Compare
#print axioms StefPrime.Compare.raw_slope
#print axioms StefPrime.Compare.localTest
#print axioms StefPrime.Compare.fromSoft
