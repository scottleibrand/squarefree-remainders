import TripleShapeCharge
namespace TripleCount.Shape
open Real Filter TripleEntropy Occupation AiryODE
noncomputable section
variable {v H : ℝ} {K i : ℕ}

structure Regime (v H : ℝ) (K : ℕ) : Prop where
  pc : 0 < centre v
  pk : 0 < K
  ph : 1 ≤ H
  many : H^2 ≤ K
  low : (K:ℝ) ≤ H^3
  high : H^3/K ≤ (1+3/H)/centre v

theorem regime (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K → Regime v (heightScale N) K := by
  obtain ⟨_,pc,uc⟩ := centreRange hv eq
  filter_upwards [durationBounds,startCost zero_lt_one,
    heightLimit.eventually (eventually_ge_atTop 1),
    heightLimit.eventually (eventually_ge_atTop (2/centre v))] with N t s ph big
  intro K h
  have pk := (slotBounds hv eq t.1 h).1
  have k : (0:ℝ) < K := by positivity
  have hp : 0 < heightScale N := by linarith
  have cb := cube (by linarith [t.1,t.2.2] : 0 ≤ T N)
  have a : (heightScale N)^2 ≤ K := by
    have u : (heightScale N)^3 ≤ 2*duration N := cb.le.trans t.2.1
    linarith only [mul_le_mul_of_nonneg_left u pc.le,h.1,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ pc).mp big) (sq_nonneg (heightScale N))]
  refine ⟨pc,pk,ph,a,?_,?_⟩
  · have sq : 120 ≤ √(duration N) :=
      (le_sqrt (by norm_num) (by linarith [t.1])).mpr (by norm_num;linarith [t.1])
    have dt : 0 ≤ duration N := by linarith [t.1]
    rw [cb]
    linarith only [h.2,t.2.2,mul_le_mul_of_nonneg_right uc dt,
      mul_le_mul_of_nonneg_right sq (sqrt_nonneg (duration N)),sq_sqrt dt,dt]
  · have l : L N ≤ 3*heightScale N := by
      have y := log_pow (heightScale N) 3
      rw [cb] at y
      unfold L
      rw [y];push_cast;linarith [log_le_sub_one_of_pos hp]
    have d : (heightScale N)^3 ≤ duration N + 3*heightScale N := by
      rw [cb,duration];linarith
    rw [div_le_div_iff₀ k pc,add_mul,one_mul,div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ hp]
    have e : (heightScale N)^3 * centre v - K ≤ 3*heightScale N :=
      by linarith only [mul_le_mul_of_nonneg_right d pc.le,h.1,mul_le_mul_of_nonneg_right uc hp.le,hp]
    linarith only [mul_le_mul_of_nonneg_right e hp.le,a]

lemma Regime.multRange (c : Regime v H K) : mult H K ∈ Set.Icc 1 (32/centre v) := by
  have p := c.pc
  have k : (0:ℝ) < K := by exact_mod_cast c.pk
  have ph : 0 < H := by linarith [c.ph]
  have lo : 1 ≤ 1+1/H := le_add_of_nonneg_right (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ lo)
    ((one_le_div k).mpr c.low),?_⟩
  have hi : 1+1/H ≤ 2 := by linarith [div_le_self zero_le_one c.ph]
  have h3 : 1+3/H ≤ 4 := by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 3) c.ph]
  unfold mult
  have a := mul_le_mul (pow_le_pow_left₀ (by positivity) hi 3)
    (c.high.trans (div_le_div_of_nonneg_right h3 p.le)) (by positivity) (by positivity)
  exact a.trans (by apply le_of_eq;ring)
end
end TripleCount.Shape
#print axioms TripleCount.Shape.regime
#print axioms TripleCount.Shape.Regime.multRange
