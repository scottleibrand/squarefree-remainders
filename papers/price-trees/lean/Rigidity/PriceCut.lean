import Rigidity.PriceSpace
import Rigidity.RatePower
import Rigidity.SharpBetaDelete

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}

theorem priceAt_min (x : PriceBox) (w : List Bool) : 1 ≤ priceAt x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons b w ih =>
    exact one_le_mul_of_one_le_of_one_le (by linarith [(x [] b).2.1]) (ih _)

theorem priceAt_mono (x : PriceBox) {v w : List Bool} (h : v <+: w) :
    priceAt x v ≤ priceAt x w := by
  obtain ⟨s,rfl⟩ := h
  rw [priceAt_append]
  exact le_mul_of_one_le_right (priceAt_pos _ _).le (priceAt_min _ _)

theorem priceAt_cone (x : PriceBox) (h : SpectralLabels L W) :
    lowerCone L (fun i => priceAt x (W i)) := by
  refine ⟨fun _ => priceAt_pos _ _,fun i j he => ?_⟩
  obtain ⟨⟨s,e⟩,hne⟩ := (h.ancestor i j).mp he
  cases s with
  | nil => exact (hne (h.inj (by simpa using e))).elim
  | cons b s =>
    have ht : W i ++ [b] <+: W j := ⟨s,by simpa using e⟩
    apply le_trans _ (priceAt_mono x ht)
    rw [priceAt_child,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (x _ b).2.1) (priceAt_pos _ _).le

theorem priceAt_budget (hz : limitingExponent z) (hk : 2 ≤ k) (x : PriceSpace)
    (h : SpectralLabels L W) (hR : 1 ≤ R) (hb : ∀ i, priceAt x.val (W i) ≤ R) :
    (k:ℝ)^(1/z) ≤ (k:ℝ) * (12*R) := by
  let t := (log 3 - 1)⁻¹
  have hg : 0 < log 3 - 1 := by linarith [log_three_gt_d9]
  have ht : 0 < t := inv_pos.mpr hg
  let a (i : Slot k) := priceAt x.val (W i)
  let b (i : Slot k) := t * a i
  have hc := priceAt_cone x.val h
  have hc' : lowerCone L b := by
    refine ⟨fun i => mul_pos ht (hc.1 i),fun i j he => ?_⟩
    dsimp only [b]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc.2 i j he) ht.le
  have hs : sharpSuper L b := by
    intro A ha hn
    have e := x.property [] hk h A ha hn
    change log 3 - 1 ≤ lowerSurplus L A a at e
    have hb' : lowerSurplus L A b = t * lowerSurplus L A a := by
      rw [lowerSurplus,lowerSurplus,lowerPress_scale (p:=a) ht.le (fun _ => rfl),
        mul_sub,mul_sum]
    rw [hb']
    exact (inv_mul_cancel₀ hg.ne').symm.le.trans (mul_le_mul_of_nonneg_left e ht.le)
  have hu := (sharpSuper_beta hk h.canonical hc' hs).trans (beta_rate_bound hz hk)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : (0:ℝ) < k := by linarith
  have hn : 0 ≤ ∑ i, b i := sum_nonneg (fun i _ => (hc'.1 i).le)
  rw [neg_div,rpow_neg hkp.le,←one_div] at hu
  apply ((one_div_le_one_div (by positivity) (by positivity)).mp hu).trans
  have hb' : ∑ i, b i ≤ (k:ℝ) * (11*R) := by
    have ht' : t ≤ 11 := (inv_le_iff_one_le_mul₀ hg).mpr (by linarith [log_three_gt_d9])
    apply le_trans (sum_le_card_nsmul _ _ (11*R) (fun i _ =>
      mul_le_mul ht' (hb i) (hc.1 i).le (by norm_num)))
    rw [nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by linarith)
  nlinarith [one_le_mul_of_one_le_of_one_le hk' hR]

theorem price_card_rate (hz : limitingExponent z) (hz' : z < 1)
    {s : ℝ} (hs : 0 < s) (hR : 1 ≤ R) (h : s^(1/z) ≤ s * (12*R)) :
    s ≤ (12*R)^(z/(1-z)) := by
  have hd : 0 < z/(1-z) := div_pos hz.1 (by linarith)
  have hx : s^(1/z-1) ≤ 12*R := by
    rw [rpow_sub hs,rpow_one,div_le_iff₀ hs,mul_comm]
    exact h
  have hp := rpow_le_rpow (by positivity) hx hd.le
  rw [←rpow_mul hs.le,show (1/z-1)*(z/(1-z)) = 1 by
    field_simp [hz.1.ne',sub_ne_zero.mpr hz'.ne'],rpow_one] at hp
  exact hp

theorem price_enumerate (S : Finset (List Bool)) :
    ∃ W : Slot (S.card+1) → List Bool, Function.Injective W ∧
      (∀ u, u ∈ S ↔ ∃ i, W i = u) ∧ (∀ i j, W i <+: W j → i ≠ j → i < j) := by
  let e : Slot (S.card+1) ≃o S := S.orderIsoOfFin (by simp)
  refine ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h),?_,?_⟩
  · intro u
    exact ⟨fun hu => ⟨e.symm ⟨u,hu⟩,by simp⟩,by rintro ⟨i,rfl⟩; exact (e i).property⟩
  intro i j h hn
  have hle (s t : List Bool) : s ≤ s ++ t := by
    induction s with
    | nil => cases t with
      | nil => exact le_rfl
      | cons _ _ => exact le_of_lt (List.Lex.nil)
    | cons a s ih => exact List.cons_le_cons a ih
  obtain ⟨t,ht⟩ := h
  exact lt_of_le_of_ne (e.le_iff_le.mp (Subtype.coe_le_coe.mp
    ((hle _ t).trans_eq ht))) hn

end
end Rigidity
