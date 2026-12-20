import AtomZero
import AtomLawQuestion

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Monotone finite approximations to the law. -/
def below (B : ℕ) (z : ℝ) (n : ℕ) :=
  model B (modulus B).totient 1 n ≤ z

lemma sieve_eq (B : ℕ) : sievePrimes B = primes B := by
  ext
  simp [sievePrimes,primes,Allowed]

lemma keep_eq (B : ℕ) : sieveKeep B = expected B := by rw [sieveKeep,sieve_eq,expected]

lemma hist_eq (B : ℕ) (z : ℝ) : histogram B z = circle (modulus B) (below B z) / 2 := by
  have eq : sieveMod B = modulus B := by rw [sieveMod,sieve_eq,Representation.modulus]
  unfold histogram circle
  rw [eq,flag_sum,size]
  congr 4

lemma hist_range (B : ℕ) (z : ℝ) : 0 ≤ histogram B z ∧ histogram B z ≤ 1/2 := by
  rw [hist_eq,circle]
  have mp := modulus_pos B
  refine ⟨div_nonneg (div_nonneg (sum_nonneg fun _ _ => nn _) (by positivity))
    (by norm_num),div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  rw [div_le_one (by positivity)]
  exact (sum_le_sum fun _ _ => flag_le_one _).trans_eq (by simp)

lemma hist_mono (B : ℕ) : Monotone (histogram B) := by
  intro z v le
  rw [hist_eq,hist_eq,circle,circle]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  by_cases ok : below B z n
  · rw [yes ok,yes (show below B v n from le_trans ok le)]
  rw [no ok]
  exact nn _

lemma repeats_below (B : ℕ) (z : ℝ) : repeatsAt (modulus B) (below B z) := by
  intro a b e
  rw [below,below,Representation.periodic e]

lemma hist_period (B : ℕ) (z : ℝ) :
    Tendsto (fun X => Branch.freq X (oddSet (below B z))) atTop (𝓝 (histogram B z)) := by
  rw [hist_eq]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [odd_error (Nat.coprime_two_left.mp (modulus_odd B))
    (repeats_below B z) (half_pos ep)] with X h
  rw [Real.dist_eq]
  linarith

lemma hist_cutoff (z : ℝ) : Monotone (fun D => histogram D z) := by
  intro D B le
  refine le_of_tendsto_of_tendsto (hist_period D z) (hist_period B z) ?_
  filter_upwards with X
  apply Branch.freq_mono
  rintro n _ ⟨o,h⟩
  exact ⟨o,(monotone_model (common_cycle B) (common_cycle D) le 1 n).trans h⟩

lemma hist_bound (z : ℝ) : BddAbove (Set.range fun D => histogram D z) :=
  ⟨1/2,by rintro _ ⟨D,rfl⟩;exact (hist_range D z).2⟩

theorem hist_limit (z : ℝ) : Tendsto (fun D => histogram D z) atTop (𝓝 (law z)) :=
  tendsto_atTop_ciSup (hist_cutoff z) (hist_bound z)

lemma hist_below (D : ℕ) (z : ℝ) : histogram D z ≤ law z := le_ciSup (hist_bound z) D

lemma law_mono : Monotone law :=
  fun z v le => le_of_tendsto_of_tendsto (hist_limit z) (hist_limit v)
    (Eventually.of_forall fun D => hist_mono D le)

end
end LocalLaw
