import Rigidity.NecGoal
import Rigidity.ProblemOneProof

/-! Entropy necessity in the original independent Bernoulli model.
No change of law, smoothing or regular-occupancy hypothesis is required. -/
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}


theorem loose_necessity {k : ℕ} (hk : 2 ≤ k) : looseNecessity k := by
  intro b c hb hbc hg ε hε
  let M := ((k:ℝ)+1)*4*Fintype.card (BitColumn k)
  have hM : 0 < 1+M := by unfold M; positivity
  let u := min (1/2:ℝ) (ε/(1+M))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu' : u ≤ 1/2 := min_le_left _ _
  have hsmall : 2*u^2+((k:ℝ)+1)*4*u*Fintype.card (BitColumn k) ≤ ε := by
    have h := (le_div_iff₀ hM).mp (show u ≤ ε/(1+M) from min_le_right _ _)
    unfold M at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hu' hu.le]
  obtain ⟨C,hC⟩ := nec_dual_exists k
  have hlog : Tendsto (fun D : ℝ => logProb D (indexedEvent k c D)) atTop (𝓝 1) :=
    (tendsto_congr' (indexedProb_eq k c)).mpr hg.2
  have hsucc : ∀ᶠ N : ℕ in atTop, 3/4 ≤ logProb (exp N) (indexedEvent k c (exp N)) :=
    (hlog.comp (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (le_mem_nhds (by norm_num : (3:ℝ)/4 < 1))
  have hdata : ∀ᶠ N : ℕ in atTop, ∀ d : Fin (k+1),
      log (2*((k:ℝ)+1)*(Fintype.card (NecRecord k d.val N):ℝ)) ≤ u^2*N :=
    eventually_all.mpr (fun d => necRecord_small k d.val (u^2) (by positivity))
  have hall : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, r ≤ k ∧ ∃ F : LooseFlag k r, approximateCharge F b ε := by
    filter_upwards [hsucc,hdata,necFee_small k hC.1 (u^2) (by positivity),
      necSmall_const 256 1 zero_lt_one,necSmall_const 2 u hu,
      necSmall_const 2 c (hb.trans hbc)] with N he hrec hfee h256 h2 hc
    rw [one_mul] at h256
    obtain ⟨r,hr,R,Ω,hs,hf,hm⟩ := nec_mass_record hk h256 hbc (by rwa [mul_comm]) he hrec
    exact ⟨r,hr,nec_from_record hu hu' h2 (by linarith) hb hC hr hfee hsmall R Ω hs hf hm⟩
  exact hall.exists.choose_spec

end
end Rigidity
