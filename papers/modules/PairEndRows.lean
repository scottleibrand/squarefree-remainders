import SlopeRate
import PairFiveConclusion

/-! A reusable version of the edge argument, separating the comparison
exponent from the geometry of the choices. The only quantitative inputs
are a labelled law, a model tail for each row, and the stronger interior
bound. SlopeLines, SlopeUnion and SlopeRate give the original proof at
28/43. The three estimates here keep the exponent free. -/
namespace PairEnd
open Slope Finset Filter Real TowellStatement Probe PowerStatement
open scoped Classical Topology
noncomputable section
variable {δ a b ε : ℝ} {K : ℕ} {P Q : ℕ → Prop}

/-- A row rule can vary with the upper endpoint X. It must report exact
labels for the test R and satisfy the model estimate over this family. -/
theorem row_cost {z : ℝ} (zp : 0 < z) (law : PairInput.Labelled z) {R : ℕ → Prop} (rows : ℕ → Finset ℕ)
    (primes : ∀ X : ℕ, ∀ p ∈ rows X, p.Prime ∧ 2 < p)
    (visible : ∀ X : ℕ, displays R (rows X) X)
    (tiny_line : ∀ᶠ L : ℕ in atTop, ∀ W : ℕ, δ*L ≤ (W:ℝ) →
      ∀ S : Finset ℕ, line S W → ∀ N : ℕ, N ≤ 2^(L+1) →
        (N:ℝ)*prob (rows (2^(L+1))) S (a*W) ≤ 2)
    (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∀ W : ℕ, δ*L ≤ (W:ℝ) → W ≤ L → ∀ S : Finset ℕ, line S W →
        Probe.band (shortfall R a W S) L ≤ C*((2:ℝ)^L)^(z+ε) := by
  obtain ⟨γ,gp,h⟩ := law ε ep
  obtain ⟨C,cp,u⟩ := h 1 (by norm_num)
  obtain ⟨J,step⟩ := eventually_atTop.mp u
  let β := z+ε
  have bp : 0 < β := by unfold β;positivity
  refine ⟨2+C*(2:ℝ)^β,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop J,tiny_line] with L lg tiny
  intro W size wl S shape
  obtain ⟨card,even⟩ := line_info shape
  let X := (2:ℕ)^(L+1)
  have x : L+1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) le_rfl
  have xl : J ≤ X := by
    have up : L+1 < X := Nat.lt_two_pow_self
    omega
  have pr := primes X
  have sz : (S.card:ℝ) ≤ 1*(Nat.log 2 X:ℝ)^γ := by
    rw [one_mul]
    have t : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
    exact (Nat.cast_le.mpr (card.trans (wl.trans ((Nat.le_succ L).trans x)))).trans
      ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le t gp.le))
  rcases suffix_for a W L (visible _) even with z | ⟨b,N,odd,lo,hi,cap,eq⟩
  · rw [z]
    positivity
  have comp := (abs_le.mp (step X xl (rows X) S b N (low (rows X) S (a*W)) pr sz
    odd lo hi (by intro s;unfold low;split <;> norm_num))).2
  rw [eq] at comp
  have short := tiny W size S shape N cap
  have scale : (X:ℝ)^β = 2^β*((2:ℝ)^L)^β := by
    rw [show X = (2:ℕ)^(L+1) from rfl,Nat.cast_pow,Nat.cast_ofNat,pow_succ',
      mul_rpow (by positivity) (by positivity)]
  have one : 1 ≤ ((2:ℝ)^L)^β := one_le_rpow (one_le_pow₀ (by norm_num)) bp.le
  change _ - (N:ℝ)*prob (rows X) S (a*W) ≤ C*(X:ℝ)^β at comp
  rw [scale] at comp
  change _ ≤ (2+C*(2:ℝ)^β) * ((2:ℝ)^L)^β
  linarith only [comp,short,one]

theorem join_rows {R : ℕ → Prop} {z : ℝ} {ε : ℝ} (K : ℕ) (ep : 0 < ε)
    (pay : ∀ τ : ℝ, 0 < τ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ W : ℕ, δ*h ≤ (W:ℝ) → W ≤ h →
        ∀ S : Finset ℕ, line S W →
          band (shortfall R a W S) h ≤ C*((2:ℝ)^h)^(z+τ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      band (fun n => ¬prepared R a δ h K n) h ≤ C*((2:ℝ)^h)^(z+ε) := by
  obtain ⟨C,cp,pay⟩ := pay _ (half_pos ep)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [pay,absorb (K+3) (half_pos ep)] with h cost reserve
  apply (union_bound K (by positivity) cost).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left reserve (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq
  conv_rhs => rw [show z+ε=ε/2+(z+ε/2) by ring,rpow_add (by positivity)]
  ring

lemma unite {z : ℝ} (floor : 423/709 ≤ z) {R : ℕ → Prop} (m : few Q)
    (pay : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      band (fun n => ¬prepared R b δ h K n) h ≤ C*((2:ℝ)^h)^(z+ε))
    (test : ∀ᶠ h : ℕ in atTop, ∀ n ∈ Ioc (2^h) (2^(h+1)),
      P n → prepared R b δ h K n → Q n) :
    ExceptionQuestion.atMost (total P) z := by
  intro β bp
  obtain ⟨C,cp,u⟩ := pay _ (sub_pos.mpr bp)
  obtain ⟨M,mp,w⟩ := middle m (show (423:ℝ)/709 < β by linarith)
  refine global (show 0 < C+M by positivity) (by linarith) ?_
  filter_upwards [test,u] with h l r
  rw [add_sub_cancel] at r
  rw [add_mul]
  let F := fun n => ¬prepared R b δ h K n
  have sub : band P h ≤ band (fun n => F n ∨ Q n) h :=
    band_mono (fun n j p => or_iff_not_imp_left.mpr fun z => l n j p (by simpa [F] using z))
  exact sub.trans ((either_cost h F Q).trans (add_le_add r (w h)))

#print axioms row_cost
#print axioms join_rows
#print axioms unite
end
end PairEnd
