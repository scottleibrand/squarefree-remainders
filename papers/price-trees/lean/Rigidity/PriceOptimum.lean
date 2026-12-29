import Rigidity.PriceAdmit
import Rigidity.MemoryUpper
import Rigidity.SpectralShell

/-! SharpSeries optimizers are sufficient for the stationary principle.
Use one coarse finite state to bound z away from one. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}

theorem price_half (hz : limitingExponent z) : z ≤ 1/2 := by
  let M : SpectralRows Unit (fun _ => Unit) :=
    ⟨fun _ _ _ => (),fun _ _ _ => 5/2,fun _ _ _ => ⟨le_rfl,by norm_num⟩⟩
  have h : memoryEmbedding M := by
    intro m hm L p hc hp _
    refine ⟨fun _ => (),fun _ => (),fun _ _ _ => rfl,?_⟩
    intro i j hd
    change 5/2 * p i ≤ p j
    have h := (hp.ranges hm hc).lo _ _ hd
    exact (le_div_iff₀ (hp.cone.1 _)).mp (le_trans (by linarith [sharp_ratio_bounds.1]) h)
  simpa only [show (1:ℝ) + 1 = 2 by norm_num] using
    h.strict hz zero_lt_one (M.value_one.trans_lt (by norm_num))

theorem price_spectral (x : PriceSpace) (w : List Bool) :
    spectralPrice priceChild priceRatio x w = priceAt x.val w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => rw [spectralPrice,priceAt,ih];rfl

theorem price_extension (hk : 2 ≤ k) (hc : canonicalRows L) (hp : SharpSeries L 1 p) :
    ∃ (W : Slot k → List Bool) (x : PriceSpace), SpectralLabels L W ∧
    ∀ i, spectralPrice priceChild priceRatio x (W i) ≤ p i := by
  obtain ⟨W,h⟩ := hc.spectralLabels
  obtain ⟨x,hg⟩ := price_graft hk h hp
  refine ⟨W,⟨x,hg.admissible hk h hp⟩,h,fun i => ?_⟩
  obtain ⟨a,ha⟩ := h.closed i [] (by simp)
  rw [price_spectral]
  exact (le_mul_of_one_le_left (priceAt_pos x _).le (hp.base a)).trans_eq
    (hg.1 _ ha i).symm

instance priceSpace_nonempty : Nonempty PriceSpace := by
  obtain ⟨L,p,hc,hp,_⟩ := sharpBetaMinimum (k:=2) le_rfl
  obtain ⟨_,x,_⟩ := price_extension le_rfl hc hp
  exact ⟨x⟩

theorem price_limit_cost (hz : limitingExponent z) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : SplitRows k) (W : Slot k → List Bool) (x : PriceSpace), SpectralLabels L W ∧
      ∑ i, spectralPrice priceChild priceRatio x (W i) ≤ 100 * (k:ℝ)^(1/z) := by
  obtain ⟨L,p,hc,hp,hb,_⟩ := sharpBetaMinimum hk
  obtain ⟨W,x,h,he⟩ := price_extension hk hc hp
  refine ⟨L,W,x,h,le_trans (sum_le_sum (fun i _ => he i))
    ((memory_cost hk hp.cone.1 hb hz).trans ?_)⟩
  have ht : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by linarith) (by linarith) (one_div_pos.mpr hz.1).le) (by norm_num)

theorem price_bounds (hz : limitingExponent z) :
    SpectralBounds priceChild priceRatio (z/(1-z)) := by
  have hx := (price_half hz).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨C,hc,hu⟩ := price_power_bound hz hx
  exact ⟨1,C,zero_lt_one,hc,spectral_no_strict
    (fun i x => (priceRatio_bounds i x).1) (fun i x => (priceRatio_bounds i x).2)
    hz.1 hx (by norm_num) (price_limit_cost hz),hu⟩


end
end Rigidity
