import Rigidity.MemoryDual
import Rigidity.MemoryAim
import Rigidity.RatePower

/-! A finite witness may depend on the cutoff R. The constant C may
depend on the memory length but is chosen before R. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {z s C R e : ℝ}

theorem memory_power_rate (hz : limitingExponent z) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (he : 0 < e) (he' : e ≤ 1/1000000)
    (hs : memorySuper L p e) :
    (k:ℝ)^(1/z) ≤ 1+memoryClock e (20*∑ i, p i) := by
  have hn := (memory_beta hk hc hp he he' hs).trans (beta_rate_bound hz hk)
  have hu : 0 ≤ 20 * ∑ i, p i :=
    mul_nonneg (by norm_num) (sum_nonneg (fun i _ => (hp.1 i).le))
  have hm : 0 ≤ memoryClock e (20 * ∑ i, p i) :=
    add_nonneg hu (mul_nonneg (by norm_num) (memory_power_nonneg hu e))
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [neg_div,rpow_neg hk'.le,←one_div] at hn
  exact (one_div_le_one_div (by positivity) (by positivity)).mp hn

theorem memory_clock_growth {x y : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hy : 1 ≤ y) (h : x ≤ y) :
    1 + memoryClock e x ≤ 102*y^(1+42*e) := by
  have hu : 1 ≤ 1+42*e := by linarith
  have hv : y ≤ y^(1+42*e) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hy hu
  have := memory_clock_mono he hx h
  unfold memoryClock memoryPower at *
  linarith

theorem memory_witness (hz : limitingExponent z) (hs : 0 < s) (hk : 2 ≤ k)
    (hc : canonicalRows L) (hp : lowerCone L p) (he : 0 < e) (he' : e ≤ 1/1000000)
    (hg : memorySuper L p e) (hC : 1 ≤ C) (hR : 1 ≤ R) (hRs : R^s ≤ (k:ℝ))
    (hcost : ∑ i, p i ≤ C*(k:ℝ)*R) :
    (k:ℝ)^(1/z-(1+1/s)*(1+42*e)) ≤ 102*(20*C)^(1+42*e) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : (0:ℝ) < k := by linarith
  have hc' : 1 ≤ 20*C := by linarith
  have hrr := rpow_le_rpow (by positivity) hRs (by positivity : 0 ≤ (1/s:ℝ))
  rw [←rpow_mul (by linarith),mul_one_div,div_self hs.ne',rpow_one] at hrr
  have hcc : 20 * ∑ i, p i ≤ (20*C)*((k:ℝ)^(1+1/s)) := by
    apply le_trans (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 20))
    rw [rpow_add hkp,rpow_one,←mul_assoc,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_left hrr (by positivity)
  have hx : 0 ≤ 20 * ∑ i, p i :=
    mul_nonneg (by norm_num) (sum_nonneg (fun i _ => (hp.1 i).le))
  have h := (memory_power_rate hz hk hc hp he he' hg).trans
    (memory_clock_growth he hx (one_le_mul_of_one_le_of_one_le hc'
      (one_le_rpow hk' (by positivity : 0 ≤ 1+1/s))) hcc)
  rw [mul_rpow (by linarith) (by positivity),←rpow_mul hkp.le,←mul_assoc] at h
  rw [rpow_sub hkp]
  exact (div_le_iff₀ (by positivity)).mpr h

theorem memoryRelaxedBound_proof : memoryRelaxedBound := by
  intro z s n hz hn hs hg
  obtain ⟨C,hC,hg⟩ := hg
  have he := memoryE_pos n
  have hz' := hz.1
  by_contra! h
  have hb : 0 < 1/z-(1+1/s)*(1+42*memoryE n) := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ hz']
    rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at h
    field_simp
    linarith only [h]
  have hU := (tendsto_rpow_atTop hb).comp (tendsto_rpow_atTop hs)
  obtain ⟨R,hR,hr,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hg.and (hU.eventually (eventually_gt_atTop (102*(20*C)^(1+42*memoryE n)))))).exists
  obtain ⟨k,hk,hRs,L,p,hc,hp,hsu,hcost⟩ := hr
  exact hh.not_ge ((rpow_le_rpow (by positivity) hRs hb.le).trans
    (memory_witness hz hs hk hc hp he (memory_small hn) hsu hC hR hRs hcost))

theorem memoryBound_proof : memoryBound := by
  intro z s n hz hn hs hg
  refine memoryRelaxedBound_proof hz hn hs ⟨1,le_rfl,?_⟩
  filter_upwards [hg] with R hR
  obtain ⟨k,hk,hRs,L,p,τ,hc,h,hcost⟩ := hR
  exact ⟨k,hk,hRs,L,p,hc,h.cone.lower,h.super hk hc hn,by simpa using hcost⟩

end
end Rigidity
