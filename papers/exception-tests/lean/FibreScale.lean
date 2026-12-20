import FibreDirect

/-! A uniform transfer with the sample below 2^L and the odd integers in the later dyadic block. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma overhead (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)+6 ≤ size L ε := by
  have p := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [log_cost ep (show 0 < 2/log 2 by positivity),eventually_ge_atTop 6] with L big le
  rw [log_pow,show 2/log 2*((L:ℝ)*log 2) = 2*L by field_simp] at big
  linarith [show (6:ℝ) ≤ L by exact_mod_cast le]

lemma mass_charge (S : ℕ → Prop) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, T^3 ≤ 2^L → plenty S L T ε → ∀ c : ℕ,
      2^L*mass c L T ≤ 72*(losses S c L).card*size L (3*ε) := by
  filter_upwards [incidence_at S ep] with L g
  intro T small dist c
  have h := g T small dist c
  rw [size_sub,← mul_div_assoc,div_le_iff₀ (size_pos ..)] at h
  rwa [mul_comm]

lemma residual (X T L : ℕ) (K : ℝ) (ep : 0 < ε) (kp : 1 ≤ K)
    (tp : 0 < T) (small : T^3 ≤ 2^L) (big : (L:ℝ)+6 ≤ size L ε) (hx : X = 2^(L+7)) :
    (X:ℝ)*((L+6:ℝ)/T)+Rankin.price X T T ε*K ≤
      (1+2*K)*128*(2^L/(T:ℝ))*size L (3*ε) := by
  subst X
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have p := show 0 < K by linarith
  have a : (2:ℝ)^(L+7)*((L+6:ℝ)/T) ≤ 2^(L+7)*(size L ε/T) := by gcongr
  apply (add_le_add a (mul_le_mul_of_nonneg_right (price_bound tp small ep) p.le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (size_mono L (show ε ≤ 3*ε by linarith))
    (by positivity : (0:ℝ) ≤ (1+2*K)*128*(2^L/(T:ℝ))))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem compare (hc : c.Coprime 36) (S : ℕ → Prop) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, 0 < T → T^3 ≤ 2^L →
      plenty S L T ε →
      (Law.Far.exceptions (L+6) (2^(L+7)):ℝ) ≤
        C*((losses S c L).card + (2:ℝ)^L/T)*size L (3*ε) := by
  obtain ⟨K,kp,v⟩ := finite hc ep
  have pk := show 0 < K by linarith
  refine ⟨(432*72+1+2*K)*128,by positivity,?_⟩
  filter_upwards [mass_charge S ep,overhead ep] with L main big
  intro T tp lt haveAll
  have z : T^2 ≤ 2^(L+7) := ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 3)).trans lt).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have left : 432*((2^(L+7):ℕ):ℝ)*mass c L T ≤
      (432*72+1+2*K)*128*(losses S c L).card*size L (3*ε) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
    have a := main T lt haveAll c
    have g := mul_nonneg (show 0 ≤ (1+2*K) by linarith)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (losses S c L).card) (size_pos L (3*ε)).le)
    nlinarith only [a,g]
  apply (v L T _ tp z).trans
  rw [mul_add,add_mul]
  exact add_le_add left ((residual _ _ _ _ ep kp tp lt big rfl).trans
    (by have := size_pos L (3*ε);gcongr;linarith))

end
end ShiftGap.Price.Fibre
