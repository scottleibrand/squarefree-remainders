import TripleResidual
namespace TripleCount
open Real Filter Finset TripleEntropy
noncomputable section

def centreIndex (v t : ℝ) (i : ℕ) := ⌊centre v*t⌋₊ + 1 + 3*i
def counts (v t : ℝ) : Tiles :=
  (range ⌊√t⌋₊).image (fun i => countAt t (centreIndex v t i))

theorem countsEnough {v t S : ℝ} (ht : 14400 ≤ t) (hs : S ≤ 2*t) :
    1/4 * √S ≤ ((counts v t).card:ℝ) := by
  have pt : 0 < t := by linarith
  have m : StrictMono (fun i => countAt t (centreIndex v t i)) := by
    intro i j h
    apply countDistinct pt.le
    unfold centreIndex
    omega
  rw [counts,card_image_of_injective _ m.injective,card_range]
  have a : √S ≤ 2*√t := sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt pt.le];linarith⟩
  have b : 2 ≤ √t := (le_sqrt (by norm_num) pt.le).mpr (by linarith)
  linarith only [a,b,Nat.lt_floor_add_one (√t)]

theorem countsNear {v t : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (ht : 14400 ≤ t) {n : ℕ} (hn : n ∈ counts v t) :
    ∃ K : ℕ, near v t K ∧ n = countAt t K := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp hn
  have pt : 0 < t := by linarith
  have pc := (centreRange hv eq).2.1
  have u : (i:ℝ) < ⌊√t⌋₊ := by exact_mod_cast mem_range.mp h
  have q : 1 ≤ √t := (le_sqrt (by norm_num) pt.le).mpr (by linarith)
  refine ⟨centreIndex v t i,?_,rfl⟩
  unfold near centreIndex
  push_cast
  constructor
  · linarith only [Nat.lt_floor_add_one (centre v*t),Nat.cast_nonneg (α:=ℝ) i]
  · linarith only [u,q,Nat.floor_le (sqrt_nonneg t),Nat.floor_le (mul_pos pc pt).le]

theorem durationBounds :
    ∀ᶠ N : ℕ in atTop, 14400 ≤ duration N ∧ T N ≤ 2*duration N ∧ duration N ≤ T N := by
  filter_upwards [startCost (by norm_num : (0:ℝ) < 1/2),
    tLimit.eventually (eventually_ge_atTop 28800), lLimit.eventually (eventually_ge_atTop 1)]
    with N s t l
  have a : 0 ≤ start N := mul_nonneg (by norm_num) (log_nonneg l)
  have b : L N ≤ T N := (log_le_sub_one_of_pos (by linarith : 0 < T N)).trans (by linarith)
  unfold duration
  exact ⟨by linarith,by linarith,by linarith⟩
end
end TripleCount
#print axioms TripleCount.countsEnough
#print axioms TripleCount.countsNear
#print axioms TripleCount.durationBounds
