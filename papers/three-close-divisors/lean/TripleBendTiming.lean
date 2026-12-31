import TripleAiryPrice
namespace TripleCount
open Real TripleEntropy Filter
noncomputable section
variable {v : ℝ}

def curvedCount (v : ℝ) (K : ℕ) := bendIndex v K - straightEnd K

theorem blockLengths (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
      0 < K ∧ straightEnd K + curvedCount v K = bendIndex v K ∧
      0 < straightEnd K ∧ (2*heightScale N)^2 ≤ (straightEnd K:ℝ)*(log 3)^2 ∧
      (straightEnd K:ℝ) ≤ 2*(heightScale N)^3 ∧
      (heightScale N)^2 ≤ (curvedCount v K:ℝ) ∧ (curvedCount v K:ℝ) ≤ 2*(heightScale N)^3 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pc := (centreRange hv eq).2.1
  let a := TripleEntropy.join v - 3/2
  have pa : 0 < a := sub_pos.mpr (join_range vp eq).1
  filter_upwards [durationBounds,heightLimit.eventually (eventually_ge_atTop 1),
    heightLimit.eventually (eventually_ge_atTop (12/centre v)),
    heightLimit.eventually (eventually_ge_atTop (4/(a*centre v)))] with N t ph p q
  intro K h
  obtain ⟨ht,tl,tu⟩ := t
  obtain ⟨pk,_,ar,_,size,_⟩ := slotBounds hv eq ht h
  have cb := cube (by linarith : 0 ≤ T N)
  have l : (heightScale N)^3 ≤ 2*duration N := by rw [cb];exact tl
  have big := mul_le_mul_of_nonneg_right ((div_le_iff₀ pc).mp p) (sq_nonneg (heightScale N))
  have gap := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos pa pc)).mp q) (sq_nonneg (heightScale N))
  have before := straightRange K
  have hs := one_le_pow₀ ph (n:=2)
  have wide : 4*(heightScale N)^2 ≤ (straightEnd K:ℝ) := by
    linarith only [big,mul_le_mul_of_nonneg_left l pc.le,h.1,before.1,hs]
  have left : 0 < straightEnd K := by
    exact_mod_cast (show (0:ℝ) < straightEnd K by linarith only [wide,hs])
  have edge : (K:ℝ)*TripleEntropy.join v < (bendIndex v K:ℝ)+1 := by
    rw [hingeJoin,mul_one_div];exact Nat.lt_floor_add_one _
  have z : 2*(heightScale N)^2 ≤ a*K := by
    linarith only [gap,mul_le_mul_of_nonneg_left l (mul_pos pa pc).le,
      mul_le_mul_of_nonneg_left h.1 pa.le]
  unfold a at z
  have time : (heightScale N)^2 + (straightEnd K:ℝ) ≤ bendIndex v K := by
    linarith only [before.2,z,edge,hs]
  have sm : straightEnd K ≤ bendIndex v K := by
    exact_mod_cast (show (straightEnd K:ℝ) ≤ bendIndex v K by linarith only [hs,time])
  have up : (bendIndex v K:ℝ) ≤ 2*(heightScale N)^3 := by
    have u : (bendIndex v K:ℝ) ≤ countAt (duration N) K := by
      exact_mod_cast (show bendIndex v K ≤ countAt (duration N) K by omega)
    rw [cb];linarith only [u,size,tu]
  refine ⟨pk,by unfold curvedCount;omega,left,?_,?_,?_,?_⟩
  · have g1 : 1 ≤ log 3 := by linarith [log_three_gt_d9]
    linarith only [wide,mul_le_mul_of_nonneg_left (one_le_pow₀ g1 (n:=2))
      (Nat.cast_nonneg (α:=ℝ) (straightEnd K))]
  · linarith only [hs,time,up]
  · rw [curvedCount,Nat.cast_sub sm];linarith only [time]
  · rw [curvedCount,Nat.cast_sub sm];linarith only [up,Nat.cast_nonneg (α:=ℝ) (straightEnd K)]
end
end TripleCount
#print axioms TripleCount.blockLengths
