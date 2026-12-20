import FibreReach

/-! With squarefree inputs one can take products up to a constant times X^(1/4), giving agreement of all upper exponents at least 3/4. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def fourth_cut (L : ℕ) := 2^(L/4-5)

lemma quarter (big : 20 ≤ L) : (8*(36*(fourth_cut L)^2))^2 ≤ 2^L := by
  rw [← mul_assoc]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right ((fourth_cut L)^2)
    (by decide : 8*36 ≤ 2^10)) 2).trans
  rw [fourth_cut,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma wide (L : ℕ) : size L (1/4) ≤ 64*fourth_cut L := by
  have e : 2^L ≤ (64*fourth_cut L)^4 := by
    rw [fourth_cut,show 64=(2:ℕ)^6 by decide,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : (2:ℝ)^L ≤ (64*(fourth_cut L:ℝ))^4 := by exact_mod_cast e
  have z := rpow_le_rpow (by positivity) w (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_natCast (64*(fourth_cut L:ℝ)) 4,
    ← rpow_mul (by positivity : (0:ℝ) ≤ 64*fourth_cut L)] at z
  norm_num at z
  exact z

lemma four_bound (le : (8*m)^2 ≤ X) (mp : 0 < m) :
    4*m*(1+X.sqrt) ≤ X := by
  have e : 8*m ≤ X.sqrt := le_of_not_gt fun g => (Nat.sqrt_lt'.mp g).not_ge le
  have g := Nat.mul_le_mul_right X.sqrt e
  have b := Nat.sqrt_le X
  have k := Nat.mul_le_mul_left m (show 1 ≤ X.sqrt by omega)
  nlinarith only [g,b,k]

theorem reaches_square : reaches Squarefree (1/4) := by
  intro ε ep
  filter_upwards [large ep 4,eventually_ge_atTop 20] with L h big
  have lim := quarter big
  have le : (fourth_cut L)^3 ≤ 2^L := by
    rw [fourth_cut,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fourth_cut L,by unfold fourth_cut;positivity,le,wide L,?_⟩
  intro m a dv mp b _ co
  have e := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 b) 2).trans lim
  apply le_trans _ (fourth mp dv co (four_bound e mp))
  rw [size_sub,Nat.cast_pow,Nat.cast_ofNat,← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

theorem direct (hc : c.Coprime 36) (r : reaches S δ) (b : globalCount (target S c) β)
    {γ : ℝ} (gp : 0 < γ) (g1 : 1-δ < γ) (g2 : β < γ) :
    globalCount Law.Far.failure γ :=
  (global_iff gp).mpr (one_block hc r b gp g1 g2)

theorem quarter_test (hc : c.Coprime 36) (g : 3/4 ≤ β) :
    exponent Law.Far.failure β ↔ exponent (target Squarefree c) β := by
  refine ⟨fun h γ lt => restrict_to (h γ lt) _ _,?_⟩
  intro h γ lt
  obtain ⟨η,a,b⟩ := exists_between lt
  exact direct hc reaches_square (h η a) (by linarith) (by linarith) b

end
end ShiftGap.Price.Fibre
