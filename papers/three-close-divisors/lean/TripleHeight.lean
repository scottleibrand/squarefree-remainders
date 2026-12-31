import TripleTiltPrice
namespace TripleCount
open Real Finset MeasureTheory TripleEntropy
noncomputable section

def bendPrimitive (s : ℝ) := s*log s-(s-1)*log (s-1)+log 2

lemma primitiveEntropy {s : ℝ} (h : 1 < s) :
    bendPrimitive s = s * entropy (1/s) := by
  have hs : 0 < s := by linarith
  have t := sub_pos.mpr h
  have q : 1-1/s = (s-1)/s := by field_simp
  unfold entropy bendPrimitive
  rw [q,one_div,log_inv,log_div t.ne' hs.ne']
  field_simp
  ring

lemma primitiveSlope {s : ℝ} (h : 1 < s) :
    HasDerivAt bendPrimitive (bend s) s := by
  have hs : 0 < s := by linarith
  have t := sub_pos.mpr h
  have a := hasDerivAt_id' s
  have b := a.sub_const 1
  have e := ((a.mul (a.log hs.ne')).sub (b.mul (b.log t.ne'))).add_const (log 2)
  unfold bendPrimitive bend
  rw [log_div hs.ne' t.ne']
  convert e using 1
  field_simp
  ring

lemma primitiveFlat {x : ℝ} (h : 0 ≤ x) (l : x ≤ 3/2) :
    (∫ s in (0:ℝ)..x, flatBend s) = x*log 3 := by
  have a : (∫ s in (0:ℝ)..x, flatBend s) = ∫ _ in (0:ℝ)..x, log 3 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le h] at hs
    rw [flatBend,max_eq_left (hs.2.trans l),bot]
  rw [a,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

lemma primitiveCurve {x : ℝ} (h : 3/2 ≤ x) :
    (∫ s in (0:ℝ)..x, flatBend s) = x*entropy (1/x) := by
  have z : (∫ s in (3:ℝ)/2..x, flatBend s) =
      bendPrimitive x - bendPrimitive (3/2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=bendPrimitive)
      ?_ (bendCont.intervalIntegrable _ _)
    intro s hs
    rw [Set.uIcc_of_le h] at hs
    rw [flatBend,max_eq_right hs.1]
    exact primitiveSlope (by linarith [hs.1])
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(3:ℝ)/2)
    (bendCont.intervalIntegrable _ _) (bendCont.intervalIntegrable _ _),
    primitiveFlat (by norm_num) le_rfl,z,primitiveEntropy (by linarith : 1 < x),
    primitiveEntropy (by norm_num : (1:ℝ) < 3/2),show (1:ℝ)/(3/2)=2/3 by norm_num,TripleEntropy.atMode]
  ring

lemma refSum (K i : ℕ) : meanSum (reference K) i =
    (K:ℝ) * ∫ s in (0:ℝ)..node K i, flatBend s := by
  unfold meanSum reference
  rw [←mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a:=node K) (fun _ _ => bendCont.intervalIntegrable _ _),show node K 0 = 0 by simp [node]]

theorem height {K : ℕ} (hk : 0 < K) (i : ℕ) :
    meanSum (reference K) i = if (i:ℝ) ≤ 3/2*K then (i:ℝ)*log 3
      else (i:ℝ)*entropy ((K:ℝ)/i) := by
  have p : (0:ℝ) < K := by positivity
  rw [refSum,node]
  split
  next h =>
    rw [primitiveFlat (by positivity) ((div_le_iff₀ p).mpr h),
      ←mul_assoc,mul_div_cancel₀ _ p.ne']
  next h =>
    rw [primitiveCurve ((le_div_iff₀ p).mpr (not_le.mp h).le),←mul_assoc,
      mul_div_cancel₀ _ p.ne',one_div,inv_div]

end
end TripleCount
#print axioms TripleCount.height
