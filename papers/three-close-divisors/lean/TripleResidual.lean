import TripleCountSlot
namespace TripleCount
open Real Set TripleEntropy
noncomputable section

def width (v : ℝ) := 3*(4*drift v+4)

theorem residual {v t : ℝ} {K : ℕ} (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    (ht : 14400 ≤ t) (h : near v t K) :
    |v * (t-meanSum (reference K) (bendIndex v K)) - slot v t K| ≤
      width v * √(slot v t K : ℝ) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pt : 0 < t := by linarith
  have pd : 0 < drift v := by linarith [(centreRange hv eq).1]
  obtain ⟨hk,_,rows,p,_,_⟩ := slotBounds hv eq ht h
  have row : (bendIndex v K:ℝ) + (slot v t K + 1) = countAt t K := by exact_mod_cast rows
  have z : v * (t-meanSum (reference K) (bendIndex v K)) - slot v t K =
      drift v*(centre v*t-K) + v*((K:ℝ)*areaToJoin v - meanSum (reference K) (bendIndex v K))
      + (countLine t K-countAt t K) + (bendIndex v K - (K:ℝ)*TripleEntropy.join v) + 1 := by
    rw [←row,mul_sub (drift v),←mul_assoc,show drift v * centre v = v-1/log 3 from mul_div_cancel₀ _ pd.ne']
    unfold drift countLine
    ring
  have pk : (0:ℝ) < K := by positivity
  have l : (bendIndex v K:ℝ) ≤ (K:ℝ)*TripleEntropy.join v := by
    rw [hingeJoin,mul_one_div]
    have hh : 0 < hinge v := by linarith [(hingeRange hv).1]
    exact Nat.floor_le (by positivity)
  have u : (K:ℝ)*TripleEntropy.join v < (bendIndex v K:ℝ)+1 := by
    rw [hingeJoin,mul_one_div];exact Nat.lt_floor_add_one _
  have c : √t ≤ 3*√(slot v t K:ℝ) := by
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  have q : 1 ≤ √t := (le_sqrt (by norm_num) pt.le).mpr (by linarith)
  have a := areaError hv hk
  have b := countRound pt.le K
  rw [z,width,mul_comm (3:ℝ) (4*drift v+4),mul_assoc (4*drift v+4)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4*drift v+4))
  rw [abs_le]
  constructor
  · linarith only [u,b.1,q,mul_nonneg vp.le a.1,mul_le_mul_of_nonneg_left h.2 pd.le]
  · linarith only [l,b.2,q,mul_nonneg pd.le (sqrt_nonneg t),
      mul_le_mul_of_nonneg_left h.1 pd.le,mul_le_mul_of_nonneg_left a.2 vp.le,
      mul_le_mul_of_nonneg_right hv.2.le g.le,log_three_lt_d9]
end
end TripleCount
#print axioms TripleCount.residual
