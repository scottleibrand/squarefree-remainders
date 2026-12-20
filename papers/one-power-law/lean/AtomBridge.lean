import AtomAnnulus

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A sufficiently large period converts a narrow band for the
total mass into either a band for the alternate mass or a loss of
probability between two scales. -/

lemma shell_rate (hp : p ∈ primes B) (hi : giant p) (per : cycle B T)
    (tp : 0 < τ) (le : ε + 1/(period p:ℝ) ≤ δ)
    (sl : 1/(period p:ℝ) ≤ τ/8) (st : ε ≤ τ/8) (sm : 6*ε*period p ≤ τ) (z : ℝ) :
    τ*freq B T allIdx z ε ≤ τ*freq B T altIdx (z/2) τ +
      6*(freq B T allIdx z δ - freq B T allIdx z ε) := by
  simp only [freq,← mul_div_assoc,← sub_div,← add_div, mul_sub]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← mul_sub,mul_sum,mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply by_slice hp
  intro u slc
  obtain ⟨v,w,s⟩ := splits hp hi per slc
  rw [← all_size hi.1] at le sl sm
  exact shell_bound s tp le sl st sm z

lemma big_period (un : unbounded) (ep : 0 < ε) :
    ∃ p : ℕ, giant p ∧ 1/(period p:ℝ) ≤ ε := by
  obtain ⟨L,high⟩ := exists_nat_gt (1/ε)
  obtain ⟨p,hp,hi⟩ := un L
  have pp := hi.1.2
  have pos : 0 < period p := (finOrder hi.1).orderOf_pos
  have big : L < period p := hp.trans_le (by
    rw [full_period hi]
    exact Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨p,hi,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ ep).mp (high.le.trans (by exact_mod_cast big.le))

lemma smaller_band (un : unbounded) (tp : 0 < τ) (dp : 0 < δ) (z : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ D : ℕ, ∀ B ≥ D, ∀ T, cycle B T →
      τ*freq B T allIdx z ε ≤ τ*freq B T altIdx (z/2) τ +
        6*(freq B T allIdx z δ - freq B T allIdx z ε) := by
  obtain ⟨p,hi,sl⟩ := big_period un (show 0 < min (δ/2) (τ/8) by positivity)
  obtain ⟨r,rp,sm⟩ := small_radius {p} (labels allIdx) tp
  let ε := min r (min (δ/2) (τ/8))
  have er : ε ≤ r := min_le_left ..
  have ed : ε ≤ δ/2 := (min_le_right ..).trans (min_le_left ..)
  have et : ε ≤ τ/8 := (min_le_right ..).trans (min_le_right ..)
  have ap := hi.1
  obtain ⟨low,ce⟩ := le_min_iff.mp sl
  refine ⟨ε,by unfold ε;positivity,by linarith,p,?_⟩
  intro B ge T per
  refine shell_rate (prime_mem.mpr ⟨ap,ge⟩) hi per tp (by linarith) ce et ?_ z
  rw [← all_size ap]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left er (by norm_num : (0:ℝ) ≤ 6))
    (size_nonneg _)).trans (sm _ (mem_singleton_self _))

end
end LocalLaw
