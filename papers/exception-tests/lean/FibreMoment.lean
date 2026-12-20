import FibreRich

/-! Recover the full certificate weight with one Cauchy–Schwarz step. The loss is an arbitrarily small power of the endpoint. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma mass_nn (c L T : ℕ) : 0 ≤ mass c L T :=
  sum_nonneg fun _ _ => by positivity

lemma cancel (w Y : ℝ) (wn : 0 ≤ w) (yn : 0 ≤ Y)
    (h : (size L (1-ε)*w)^2 ≤ Y*(72*2^L*w*size L ε)) :
    w*size L (1-3*ε) ≤ 72*Y := by
  rcases eq_or_lt_of_le wn with e|wp
  · rw [← e,zero_mul]
    positivity
  have pos := size_pos L ε
  have eq : size L (1-ε)^2 = size L (1-3*ε)*(2:ℝ)^L*size L ε := by
    rw [← twice,show 2*(1-ε) = (1-3*ε)+1+ε by ring,add,add]
    simp only [size,rpow_one]
  rw [mul_pow,eq] at h
  apply le_of_mul_le_mul_right _ (show 0 < w*2^L*size L ε by positivity)
  nlinarith only [h]

lemma range_bound (lt : (36*T^2)^8 ≤ 2^L) : T^3 ≤ 2^L := by
  rw [mul_pow,← pow_mul] at lt
  have e : 0 < 36^8 := by decide
  by_cases h : T=0
  · simp [h]
  exact (Nat.pow_le_pow_right (show 0<T by omega) (by decide : 3 ≤ 2*8)).trans
    ((Nat.le_mul_of_pos_left _ e).trans lt)

theorem incidence_at (S : ℕ → Prop) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, T^3 ≤ 2^L → plenty S L T ε → ∀ c : ℕ,
      mass c L T * size L (1-3*ε) ≤ 72*(losses S c L).card := by
  filter_upwards [sum_sq ep] with L finish
  intro T lt dist c
  let A := losses S c L
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (votes c L T)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have h := finish T lt A (fun n hn =>
    (mem_Ioc.mp (mem_filter.mp hn).1).2) c
  apply cancel _ _ (mass_nn ..) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ (mul_nonneg (size_pos ..).le (mass_nn ..))
    (first_at dist c) 2).trans (cs.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

theorem incidence (r : rich S) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, (36*T^2)^8 ≤ 2^L → ∀ c : ℕ,
      mass c L T * size L (1-3*ε) ≤ 72*(losses S c L).card := by
  filter_upwards [ample_sample r ep,incidence_at S ep] with L haveAll main
  exact fun T lt => main T (range_bound lt) (haveAll T lt)

end
end ShiftGap.Price.Fibre
