import TripleHeight
namespace TripleCount
open Finset Real TripleEntropy
noncomputable section

lemma flatCeiling (s : ℝ) : flatBend s ≤ log 3 := by
  let u := max ((3:ℝ)/2) s
  have hi : 3/2 ≤ u := le_max_left _ _
  have lo : 0 < u-1 := by linarith
  apply log_le_log (div_pos (show 0 < u by linarith) lo)
  rw [div_le_iff₀ lo]
  linarith

lemma hingeJoin (v : ℝ) : TripleEntropy.join v = 1/hinge v := by
  simp [TripleEntropy.join,hinge]

theorem joinHeight {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    {K r : ℕ} (hk : 0 < K) (hj : r = bendIndex v K) :
    tangent (hinge v) r K - log 3 ≤ meanSum (reference K) r := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pk : (0:ℝ) < K := by positivity
  have ⟨p0,p1,s,_⟩ := chooseCurve hv zero_lt_one
  have j : 3/2 ≤ TripleEntropy.join v := (join_range vp eq).1.le
  have lower : node K r ≤ TripleEntropy.join v := by rw [hj];exact lastNode vp K hk
  have joinEq : (K:ℝ)*TripleEntropy.join v = K/hinge v := by
    rw [hingeJoin,mul_one_div]
  have q : K/hinge v < (r:ℝ)+1 := by rw [hj];exact Nat.lt_floor_add_one _
  have l : (r:ℝ) ≤ K/hinge v := by rw [hj];exact Nat.floor_le (by positivity)
  have d : (K:ℝ)*node K r = r := mul_div_cancel₀ _ pk.ne'
  have u : (K:ℝ)*(TripleEntropy.join v-node K r) ≤ 1 := by
    rw [mul_sub,joinEq,d];linarith
  have err : (K:ℝ)*(∫ x in node K r..TripleEntropy.join v, flatBend x) ≤ log 3 := by
    have b := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) lower
      (bendCont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => flatCeiling x)
    rw [intervalIntegral.integral_const,smul_eq_mul] at b
    linarith only [mul_le_mul_of_nonneg_left b pk.le,mul_le_mul_of_nonneg_right u g.le]
  have z : tangent (hinge v) r K ≤
      (K:ℝ)*(∫ x in (0:ℝ)..TripleEntropy.join v, flatBend x) := by
    rw [primitiveCurve j,show 1/TripleEntropy.join v = hinge v by simp [hingeJoin],
      ←curved p0 p1,tangent,s,←mul_assoc,joinEq]
    have a : ((K:ℝ)/hinge v)*hinge v = K := div_mul_cancel₀ _ p0.ne'
    linarith only [mul_le_mul_of_nonneg_right l (inv_pos.mpr vp).le,
      congrArg ((TripleEntropy.penalty (hinge v)*log (3/2))*·) a]
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=node K r)
    (bendCont.intervalIntegrable _ _) (bendCont.intervalIntegrable _ _)] at z
  rw [refSum]
  linarith only [err,z]

lemma movedHeight {r K : ℕ} {d z : ℕ → ℝ} (initial : z 0 = 0)
    (step : ∀ i < r, reference K i-d i = z (i+1)-z i)
    {i : ℕ} (hi : i ≤ r) : meanSum (reference K) i - meanSum d i = z i := by
  rw [meanSum,meanSum,←sum_sub_distrib]
  refine (sum_congr rfl fun j hj => step j ((mem_range.mp hj).trans_le hi)).trans ?_
  rw [sum_range_sub,initial,sub_zero]

theorem shiftedWall {v ξ R : ℝ} (hv : 0 < v) (eq : equation v = 0)
    {K r : ℕ} (hk : 0 < K) (hj : r = bendIndex v K) {d z : ℕ → ℝ} (initial : z 0 = 0)
    (step : ∀ i < r, reference K i-d i = z (i+1)-z i)
    (px : 0 < ξ)
    (support : ∀ i ≤ r, R < z i → (3/2+ξ)*K ≤ (i:ℝ) ∧ z i ≤ R+log i/2) :
    ∀ i < r, wallAt ξ R K (i+1) (meanSum d (i+1)) := by
  intro j hj'
  let i := j+1
  have ir : i ≤ r := hj'
  have u : (i:ℝ) ≤ 1.59*K := by
    have b := (lastNode hv K hk).trans (join_range hv eq).2.le
    rw [←hj,node,div_le_iff₀ (show 0 < (K:ℝ) by positivity)] at b
    exact (show (i:ℝ) ≤ r by exact_mod_cast ir).trans (by linarith)
  have h := movedHeight initial step ir
  rw [height hk] at h
  split at h
  next l =>
    by_cases e : z i ≤ R
    · left;change (i:ℝ)*log 3 ≤ meanSum d i + R;linarith
    · have b := (support i ir (lt_of_not_ge e)).1
      exact False.elim (by linarith only [b,l,mul_pos px (show 0 < (K:ℝ) by positivity)])
  next l =>
    right
    by_cases e : z i ≤ R
    · exact Or.inl ⟨(not_le.mp l).le,u,by change (i:ℝ)*entropy ((K:ℝ)/i) ≤ meanSum d i+R;linarith⟩
    · have a := support i ir (lt_of_not_ge e)
      exact Or.inr ⟨a.1,u,by change (i:ℝ)*entropy ((K:ℝ)/i) ≤ meanSum d i+R+log i/2;linarith [a.2]⟩
end
end TripleCount
#print axioms TripleCount.joinHeight
#print axioms TripleCount.shiftedWall
