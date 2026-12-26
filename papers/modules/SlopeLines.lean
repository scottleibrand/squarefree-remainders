import SlopeLinesTransport
import SlopeLinesSample
import SlopeModelTail

/-! Uniform lower-tail estimate for a line of translated or reflected
powers. Only the line length is compared to the width of the block. -/
namespace Slope
open Finset Filter Real TowellStatement
open TowellAllStatement (pool)
open scoped Classical
noncomputable section
variable {P S : Finset ℕ} {L W N : ℕ} {δ a ε : ℝ}

lemma line_scale (d : 0 < δ) (size : δ*L ≤ (W:ℝ)) (count : N ≤ 2^(L+1)) :
    (N:ℝ) * exp (-(log 2/δ) * W) ≤ 2 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have bound : -(log 2/δ) * W ≤ -((L:ℝ) * log 2) := by
    have pay := mul_le_mul_of_nonneg_left size (div_pos lp d).le
    rw [← mul_assoc,div_mul_cancel₀ _ d.ne'] at pay
    linarith only [pay]
  have lim : (N:ℝ) ≤ (2:ℝ)^(L+1) := by exact_mod_cast count
  apply (mul_le_mul lim (exp_le_exp.mpr bound) (exp_pos _).le (by positivity)).trans
  rw [exp_neg,exp_nat_mul,exp_log (by norm_num),pow_succ]
  exact le_of_eq (by field_simp)

/-- A uniform comparison for a restricted family of prime sets needs
only one exponential rate for each fixed relative width. -/
lemma line_tail_for (Q : Finset ℕ → Prop) (d : 0 < δ)
    (short : ∀ᶠ W : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → Q P →
      prob P (Probe.powers W) (a*W) ≤ exp (-(log 2/δ)*W)) :
    ∀ᶠ L : ℕ in atTop, ∀ W : ℕ, δ*L ≤ (W:ℝ) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → Q P → ∀ S : Finset ℕ,
      line S W → ∀ N : ℕ, N ≤ 2^(L+1) → (N:ℝ)*prob P S (a*W) ≤ 2 := by
  obtain ⟨M,t⟩ := eventually_atTop.mp short
  obtain ⟨J,large⟩ := exists_nat_gt ((M:ℝ)/δ)
  filter_upwards [eventually_ge_atTop J] with L l
  intro W s P pr ok S shape N count
  have fit : M ≤ W := by
    have ok := (div_lt_iff₀ d).mp (large.trans_le (Nat.cast_le.mpr l))
    rw [mul_comm] at ok
    exact Nat.cast_le.mp (ok.le.trans s)
  rw [line_prob pr shape]
  exact (mul_le_mul_of_nonneg_left (t W fit P pr ok) (by positivity)).trans
    (line_scale d s count)

lemma line_tail (d : 0 < δ) (small : a < ShiftGap.Envelope.θ) :
    ∀ᶠ L : ℕ in atTop, ∀ W : ℕ, δ*L ≤ (W:ℝ) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → ∀ S : Finset ℕ,
      line S W → ∀ N : ℕ, N ≤ 2^(L+1) → (N:ℝ)*prob P S (a*W) ≤ 2 := by
  have ap : 0 < log 2/δ := div_pos (log_pos (by norm_num)) d
  have cut := line_tail_for (a:=a) (fun _ => True) d
    ((tail small ap).mono (fun _ u P pr _ => u P pr))
  exact cut.mono fun _ z W s P pr => z W s P pr trivial

/-- A row rule can vary with the upper endpoint X. It must report exact
labels for the test R and satisfy the model estimate over this family. -/
theorem lines_for {R : ℕ → Prop} (rows : ℕ → Finset ℕ)
    (primes : ∀ X : ℕ, ∀ p ∈ rows X, p.Prime ∧ 2 < p)
    (visible : ∀ X : ℕ, displays R (rows X) X)
    (tiny_line : ∀ᶠ L : ℕ in atTop, ∀ W : ℕ, δ*L ≤ (W:ℝ) →
      ∀ S : Finset ℕ, line S W → ∀ N : ℕ, N ≤ 2^(L+1) →
        (N:ℝ)*prob (rows (2^(L+1))) S (a*W) ≤ 2)
    (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∀ W : ℕ, δ*L ≤ (W:ℝ) → W ≤ L → ∀ S : Finset ℕ, line S W →
        Probe.band (shortfall R a W S) L ≤ C*((2:ℝ)^L)^(28/43+ε) := by
  obtain ⟨γ,gp,h⟩ := TowellStatement.result ε ep
  obtain ⟨C,cp,u⟩ := h 1 (by norm_num)
  obtain ⟨J,step⟩ := eventually_atTop.mp u
  let β := (28:ℝ)/43+ε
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

/-- The anchor and starting exponent can change with the line.
Only inputs above every shift contribute to this count. -/
theorem lines {δ a ε : ℝ} (d : 0 < δ) (small : a < ShiftGap.Envelope.θ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∀ W : ℕ, δ*L ≤ (W:ℝ) → W ≤ L → ∀ S : Finset ℕ, line S W →
        Probe.band (badLow a W S) L ≤ C*((2:ℝ)^L)^(28/43+ε) := by
  have pr : ∀ X, ∀ p ∈ pool X, p.Prime ∧ 2 < p :=
    fun _ _ m => (TowellComparison.pool_mem.mp m).2
  have tiny := (line_tail d small).mono
    (fun L z W sz => z W sz _ (pr (2^(L+1))))
  simpa only [squarefree_shortfall] using lines_for pool pr squarefree_display tiny ep

#print axioms line_scale
#print axioms line_tail_for
#print axioms line_tail
#print axioms lines_for
#print axioms lines

end
end Slope
