import Rigidity.SharpTiedComparison
import Rigidity.Comparison

namespace Rigidity
open Finset Filter Real Topology
open scoped Classical
noncomputable section
variable {k r : ℕ} {L : SplitRows k} {p : Prices k} {F : EntropyFlag k r} {a : ℝ}

theorem tied_layout_positive (hk : 2 ≤ k) (P : PressLayout F) (hc : chargedEntropy F 0)
    (hp : p ∈ tiedCone P.L) (hed : tiedEdge P.L p) (hpos : ∀ i, 0 < p i) :
    0 ≤ stagePay P.L p (pressDur P hk 0) := by
  have h : (∑ v, p v * splitTime (pressDur P hk 0) 0 v) ≤
      ∑ i, pressDur P hk 0 i * splitPressure P.L i.val p := by
    obtain ⟨C⟩ := pressCuts_exists hp.1
    simp_rw [pressDur_splitTime]
    rw [pressDur_apply P hk 0 (fun j => splitPressure P.L j.val p)]
    simp only [pressEmpty,mul_zero,zero_add]
    have hh := tiedReserve_of_cube (tiedOptimizers_proof k) (pressLocalUpper_proved k)
    exact le_trans (pressBill_integrated P hc C) (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (tiedPoint_positive P hk hh i p hp hed hpos C)
        (pressStage_nonneg hc.2.1 i))
  simp only [splitTime,zero_add] at h
  simp only [stagePay,netPressure,mul_sub,sum_sub_distrib,sub_nonneg]
  apply le_trans _ h
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm])

def tiedMonotone (L : SplitRows k) (p : Prices k) :=
  (∀ i, 0 < p i) ∧ ∀ i j, splitAncestor L i j → p i ≤ p j

theorem tied_layout (hk : 2 ≤ k) (P : PressLayout F) (hc : chargedEntropy F 0)
    (hp : tiedMonotone P.L p) (hed : tiedEdge P.L p) :
    0 ≤ stagePay P.L p (pressDur P hk 0) := by
  let f (t : ℝ) (i : Slot k) := p i + t * 2^i.val
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Continuous (fun p => stagePay P.L p (pressDur P hk 0)) := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul
      ((splitPressure_continuous P.L i.val).sub (continuous_finsetSum _ fun j _ => ?_))
    by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop
  have he : f 0 = p := by ext; simp [f]
  rw [←he]
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
    ((hs.comp hf).tendsto 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have hf' (i : Slot k) : 0 < f t i := add_pos (hp.1 i) (by positivity)
  refine tied_layout_positive hk P hc ⟨fun i => (hf' i).le,?_⟩ ?_ hf'
  · intro i j h
    exact add_lt_add_of_le_of_lt (hp.2 i j h)
      (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h.1) hpos)
  intro i j h hne
  have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i.val+1 ≤ j.val from h.1)
  rw [pow_succ] at h₁
  unfold f
  linarith [hed i j h hne,mul_le_mul_of_nonneg_left h₁ hpos.le]

/-- No normalization. All leaf prices may equal their parents' prices. -/
theorem tied_comparison (hk : 2 ≤ k) (hf : weakEntropy F) (ha : separatesBy F a) :
    ∃ (L : SplitRows k) (w : Fin k → ℝ) (j : Fin k), canonicalRows L ∧
      w ∈ probVectors (Fin k) ∧ j.val = k-1 ∧ a ≤ w j ∧
      ∀ p, tiedMonotone L p → tiedEdge L p → 0 ≤ stagePay L p w := by
  have hc := weakEntropy_charge hf ha
  obtain ⟨P⟩ := pressLayout_exists hk hc.2.2.1
  let j : Fin k := ⟨k-1,by omega⟩
  refine ⟨P.L,pressDur P hk 0,j,P.inside,
    ⟨pressDur_nonneg P hk hc.2.1,by simpa using pressDur_total P hk 0⟩,
    rfl,?_,fun _ hp hed => tied_layout hk P hc hp hed⟩
  obtain ⟨q,hq,hs⟩ := ha
  let v : Slot k := ⟨k-2,by omega⟩
  have h : a ≤ splitTime (pressDur P hk 0) 0 v := by
    rw [pressDur_splitTime]
    exact hq.trans (F.descending.antitone (P.early _ _ hs))
  have hi (i : Fin k) : v.val < i.val ↔ i = j := by
    simp only [v,j,Fin.ext_iff]
    omega
  simpa only [splitTime,zero_add,hi,sum_ite_eq',mem_univ,↓reduceIte] using h

end
end Rigidity
