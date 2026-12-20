import FibreScale

/-! The cutoff can vary with the quality of the available progression count. Directly compare the odd exceptions in (64X,128X] with sample exceptions through X. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def reaches (S : ℕ → Prop) (u : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∃ T : ℕ, 0 < T ∧ T^3 ≤ 2^L ∧
    size L u ≤ 64*T ∧ plenty S L T ε

lemma reaches_rich (r : rich S) : reaches S (1/16) := by
  intro ε ep
  filter_upwards [ample_sample r ep,eventually_ge_atTop 48] with L good big
  have b := inside big
  refine ⟨cutoff L,positive L,range_bound b,?_,good _ b⟩
  have u := cut_cost (by norm_num : (0:ℝ) ≤ 1/16) L
  rw [show (16:ℝ)*(1/16)=1 by norm_num,rpow_one,rpow_one] at u
  linarith [Nat.cast_nonneg (α:=ℝ) (cutoff L)]

theorem local_comparison (hc : c.Coprime 36) (h : reaches S δ)
    (ep : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      (Law.Far.exceptions (L+6) (2^(L+7)):ℝ) ≤
        C*((losses S c L).card + 64*size L (1-δ))*size L ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨D,dp,ok⟩ := compare hc S e
  refine ⟨D,dp,?_⟩
  filter_upwards [ok,h _ e] with L le t
  obtain ⟨T,tp,small,sz,d⟩ := t
  have w := le T tp small d
  rw [show 3*(ε/3)=ε by ring] at w
  have low : (2:ℝ)^L/T ≤ 64*size L (1-δ) := by
    rw [size_sub,← mul_div_assoc,div_le_div_iff₀ (by positivity) (size_pos ..)]
    exact (mul_le_mul_of_nonneg_left sz (by positivity : (0:ℝ) ≤ 2^L)).trans_eq (by ring)
  exact w.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right low _) dp.le) (size_pos ..).le)

lemma one_block (hc : c.Coprime 36) (h : reaches S δ)
    (b : globalCount (target S c) β) {γ : ℝ} (gp : 0 < γ)
    (g1 : 1-δ < γ) (g2 : β < γ) : localBound γ := by
  let μ := max (1-δ) β
  have lt : μ < γ := max_lt g1 g2
  obtain ⟨C,cp,ok⟩ := local_comparison hc h (sub_pos.mpr lt)
  obtain ⟨K,kp,good⟩ := b
  obtain ⟨J,v⟩ := eventually_atTop.mp ok
  refine ⟨C*(K+64),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (J+6)] with k big
  obtain ⟨L,rfl⟩ : ∃ L : ℕ, k=L+6 := ⟨k-6,by omega⟩
  have bd := good (2^L) (by positivity) (losses S c L)
    (fun n hn => (mem_Ioc.mp (mem_filter.mp hn).1).2) (fun n hn => (mem_filter.mp hn).2)
  rw [Nat.cast_pow,Nat.cast_ofNat] at bd
  have lo : ((losses S c L).card:ℝ) ≤ K*size L μ :=
    bd.trans (mul_le_mul_of_nonneg_left (size_mono L (le_max_right ..)) kp.le)
  have hi := size_mono L (show 1-δ ≤ μ from le_max_left ..)
  apply (v L (by omega)).trans
  have p := size_pos L (γ-μ)
  calc
    _ ≤ C*(K*size L μ + 64*size L μ)*size L (γ-μ) := by gcongr
    _ = C*(K+64)*size L γ := by
      have f : size L μ*size L (γ-μ) = size L γ := by rw [← add,add_sub_cancel]
      rw [← f]
      ring
    _ ≤ C*(K+64)*size (L+6) γ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) gp.le) (by positivity)

end
end ShiftGap.Price.Fibre
