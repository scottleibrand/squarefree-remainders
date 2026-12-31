import TripleTentLocate
namespace TripleCount.Tent
open Real TripleEntropy Filter
noncomputable section
variable {v w M : ℝ} {N K : ℕ}

theorem windowLarge (pc : 0 < centre v) (U : ℕ → Prop) (e : ∀ᶠ K in atTop, U K) :
    ∀ᶠ N in atTop, ∀ K, near v (duration N) K → U K := by
  obtain ⟨k,h⟩ := eventually_atTop.1 e
  filter_upwards [durationBounds,tLimit.eventually (eventually_ge_atTop (2*k/centre v))]
    with N t b
  intro K q
  apply h
  have c := (div_le_iff₀ pc).mp b
  exact_mod_cast (show (k:ℝ) ≤ K by linarith only [q.1,c,mul_le_mul_of_nonneg_left t.2.1 pc.le])

lemma sizes (pc : 0 < centre v) (pm : 0 < M) (pk : 0 < K) (hl : 0 ≤ L N)
    (ph : 1 ≤ heightScale N) (big : 6/(M*centre v) ≤ heightScale N)
    (lim : heightScale N ^ 3 ≤ 2 * duration N) (p : 0 ≤ T N)
    (h : near v (duration N) K)
    (a : M*K ≤ mass w (high w) (baseline v K) (bendIndex v K))
    (b : M*K ≤ mass w (low v w) (baseline v K) (bendIndex v K)) :
    firstSize v w N K + lastSize v w N K ≤ 1/heightScale N := by
  have k : (0:ℝ) < K := by positivity
  have hh : 0 < heightScale N := by linarith
  have l : L N ≤ 3*heightScale N := by
    have y := log_pow (heightScale N) 3
    rw [cube p] at y
    unfold L
    rw [y];push_cast;linarith [log_le_sub_one_of_pos hh]
  refine le_trans (small (by positivity : 0 ≤ L N/2) (mul_pos pm k) a b) ?_
  rw [div_le_div_iff₀ (mul_pos pm k) hh]
  have x := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos pm pc)).mp big) (sq_nonneg (heightScale N))
  linarith only [x,mul_le_mul_of_nonneg_left h.1 pm.le,mul_le_mul_of_nonneg_right l hh.le,
    mul_le_mul_of_nonneg_left lim (mul_pos pm pc).le]

theorem narrow (hv : v ∈ Set.Ioo (1/log 3) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ 6*w ≤ log 3 - 1/v ∧ 8*w ≤ ε := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have gap : 0 < log 3 - 1/v := sub_pos.mpr ((div_lt_iff₀ vp).mpr
    (by linarith [(div_lt_iff₀ g).mp hv.1]))
  let w := min 1 (min ((log 3-1/v)/6) (ε/8))
  have pw : 0 < w := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have s : w ≤ min ((log 3-1/v)/6) (ε/8) := min_le_right _ _
  exact ⟨w,pw,min_le_left _ _,by linarith [(le_min_iff.mp s).1],by linarith [(le_min_iff.mp s).2]⟩
end
end TripleCount.Tent
#print axioms TripleCount.Tent.windowLarge
#print axioms TripleCount.Tent.sizes
#print axioms TripleCount.Tent.narrow
