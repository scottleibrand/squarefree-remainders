import Rigidity.Multiplicity
import Rigidity.Branches
import Rigidity.Models

namespace Rigidity
open Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem prob_trace {D R : ℝ} (hle : R ≤ D) (E : Finset ℕ → Prop) :
    logProb D (fun A => E (A ∩ ambient R)) = logProb R E := by
  have hs : ambient R ⊆ ambient D := by
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.floor_mono hle)⟩
  simpa only [logProb,mul_ite,mul_one,mul_zero] using
    history_restrict hs (fun A => if E A then 1 else 0)

theorem prob_joint (D : ℝ) (E G : Finset ℕ → Prop) :
    logProb D E + logProb D G - 1 ≤ logProb D (fun A => E A ∧ G A) := by
  have h := logProb_mono (D := D) (E := fun A => E A ∧ ¬G A)
    (F := fun A => ¬ G A) (fun _ _ h => h.2)
  rw [logProb_complement] at h
  linarith [logProb_split D E G]

theorem two_windows {k l : ℕ} {c d D : ℝ} (hd : 1 ≤ D) (hc : 0 < c)
    (hd1 : d < 1) {A : Finset ℕ} (h : treeEvent k c D A)
    (g : treeEvent l d (D^c) (A ∩ ambient (D^c))) :
    treeEvent (k*l) (c*d) D A := by
  have hp : 0 ≤ D := zero_le_one.trans hd
  have hs : (D^c)^d ≤ D^c := by
    rw [← rpow_mul hp]
    exact rpow_le_rpow_of_exponent_le hd (by nlinarith)
  obtain ⟨L,s,hL,h1⟩ := h
  obtain ⟨R,t,hR,h2⟩ := g
  obtain ⟨U,hu,he,hf⟩ := productEqualSums L R
    (fun x hx => (h1 x hx).2) (fun y hy => (h2 y hy).2) (by
      intro x hx y hy
      refine disjoint_left.mpr ?_
      intro i hi hj
      have hi' := (mem_filter.mp ((h1 x hx).1 hi)).2
      have hj' := (mem_inter.mp (mem_filter.mp ((h2 y hy).1 hj)).1).2
      exact hi'.not_ge ((Nat.cast_le.mpr (mem_Icc.mp hj').2).trans
        (Nat.floor_le (rpow_nonneg hp c))))
  refine ⟨U,s+t,by rw [hu]; exact Nat.mul_le_mul hL hR,?_⟩
  intro W hw
  refine ⟨?_,he W hw⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := hf W hw
  intro i hi
  rw [mem_filter,rpow_mul hp]
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨ha,hb⟩ := mem_filter.mp ((h1 x hx).1 hi)
    exact ⟨ha,hs.trans_lt hb⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp ((h2 y hy).1 hi)
  exact ⟨(mem_inter.mp ha).1,hb⟩

theorem treeGood_mul {k l : ℕ} {c d : ℝ} (hc : treeGood k c) (hd : treeGood l d) :
    treeGood (k*l) (c*d) := by
  refine ⟨mul_pos hc.1 hd.1,(mul_lt_of_lt_one_right hc.1 hd.2.1).trans hc.2.1,?_⟩
  have ha := hd.2.2.comp (tendsto_rpow_atTop hc.1)
  have ht := (hc.2.2.add ha).sub_const 1
  rw [show (1:ℝ)+1-1=1 by ring] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => logProb_le_one _ _)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  have hw : D^c ≤ D := by
    simpa using rpow_le_rpow_of_exponent_le hD hc.2.1.le
  simp only [Function.comp_apply]
  rw [← prob_trace hw]
  exact (prob_joint _ _ _).trans (logProb_mono fun _ _ h =>
    two_windows hD hc.1 hd.2.1 h.1 h.2)

theorem beta_product (k l : ℕ) : beta k * beta l ≤ beta (k*l) := by
  rw [← treeBeta_eq_beta k,← treeBeta_eq_beta l,← treeBeta_eq_beta (k*l)]
  have nn (j : ℕ) : 0 ≤ treeBeta j := by rw [treeBeta_eq_beta]; exact beta_nonneg j
  by_cases h : 0 < treeBeta l
  · rw [← le_div_iff₀ h]
    refine Real.sSup_le (fun c hc => ?_) (div_nonneg (nn _) h.le)
    rw [le_div_iff₀ h,mul_comm,← le_div_iff₀ hc.1]
    refine Real.sSup_le (fun d hd => ?_) (div_nonneg (nn _) hc.1.le)
    rw [le_div_iff₀ hc.1,mul_comm]
    exact le_csSup (s := {x | treeGood (k*l) x}) ⟨1,fun _ hx => hx.2.1.le⟩ (treeGood_mul hc hd)
  rw [le_antisymm (le_of_not_gt h) (nn _),mul_zero]
  exact nn _

end
end Rigidity
