import AtomSplit

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! If the full fraction is near z for nearly all lifts at a
large-period prime, the alternate fraction must be near z/2. -/

variable {w : ℝ}

def shell (z δ ε v : ℝ) := band z δ v - band z ε v

lemma shell_nn (le : ε ≤ δ) (z v : ℝ) : 0 ≤ shell z δ ε v := by
  rw [shell,sub_nonneg,band,band]
  by_cases h : |v-z| ≤ ε
  · rw [yes h,yes (h.trans le)]
  rw [no h]
  exact nn _

lemma center_error (s : Split N S U f g v w) (le : ε + 1/size S ≤ δ)
    (hi : i ∈ range N) (near : |f i-z| ≤ ε) :
    |2*w-v| ≤ 3*(size S*ε + 1/size S*(∑ j ∈ range N, shell z δ ε (f j))) := by
  have step (j) (hj : j ∈ S) :
      |z-f j| ≤ ε + 1/size S*shell z δ ε (f j) := by
    have b : |f j-z| ≤ ε + 1/size S := by
      obtain ⟨l,h⟩ := s.regular i hi
      obtain ⟨a,c⟩ := s.regular j (s.inside hj)
      rw [abs_le]
      constructor <;> linarith [abs_le.mp near]
    rw [abs_sub_comm,shell,band,band,yes (b.trans le)]
    by_cases hit : |f j-z| ≤ ε
    · rw [yes hit,sub_self,mul_zero,add_zero]
      exact hit
    rw [no hit,sub_zero,mul_one]
    exact b
  have h := sum_le_sum step
  rw [sum_add_distrib,sum_scale,← mul_sum] at h
  have e : ε ≤ δ := (le_add_of_nonneg_right
    (div_nonneg zero_le_one (size_nonneg S))).trans le
  exact (centered s z).trans (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg s.inside (fun _ _ _ => shell_nn e _ _))
      (div_nonneg zero_le_one (size_nonneg S))))) (by norm_num))

lemma shell_cost (s : Split N S U f g v w) (le : ε + 1/size S ≤ δ)
    (sl : 1/size S ≤ τ/8) (st : ε ≤ τ/8) (sm : 6*ε*size S ≤ τ)
    (hi : i ∈ range N) (near : |f i-z| ≤ ε) (far : ¬ |g i-z/2| ≤ τ) :
    τ*N ≤ 6*∑ j ∈ range N, shell z δ ε (f j) := by
  have a := center_error s le hi near
  have b := abs_le.mp a
  have rr := s.regular i hi
  have ar := s.alternate i hi
  let G := ∑ j ∈ range N, shell z δ ε (f j)
  have lower : τ ≤ 3*(1/size S*G) := by
    unfold G
    rw [abs_le] at far
    push Not at far
    by_contra! h
    have k := far (by linarith [abs_le.mp near])
    linarith [abs_le.mp near]
  have pos := s.pos
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ pos] at lower
  have nn := zero_le_one.trans (show (1:ℝ) ≤ 1 by exact le_rfl)
  have tp : 0 ≤ τ := by linarith [div_nonneg nn pos.le]
  unfold G at lower
  linarith only [lower, mul_le_mul_of_nonneg_left s.big tp]

lemma shell_bound (s : Split N S U f g v w) (tp : 0 < τ) (le : ε + 1/size S ≤ δ)
    (sl : 1/size S ≤ τ/8) (st : ε ≤ τ/8) (sm : 6*ε*size S ≤ τ) (z : ℝ) :
    (∑ i ∈ range N, τ*band z ε (f i)) ≤
      ∑ i ∈ range N, (τ*band (z/2) τ (g i) + 6*shell z δ ε (f i)) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  by_cases ex : ∃ i ∈ range N, |f i-z| ≤ ε ∧ ¬ |g i-z/2| ≤ τ
  · obtain ⟨i,hi,h,j⟩ := ex
    have cost := shell_cost s le sl st sm hi h j
    have lo : (∑ i ∈ range N, band z ε (f i)) ≤ (N:ℝ) :=
      (sum_le_sum (fun i _ => flag_le_one _)).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left lo tp.le).trans
      (cost.trans (le_add_of_nonneg_left (mul_nonneg tp.le (sum_nonneg fun _ _ => nn _))))
  have low : ε ≤ δ := (le_add_of_nonneg_right
    (div_nonneg zero_le_one (size_nonneg S))).trans le
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => shell_nn low _ _))
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply sum_le_sum
  intro i hi
  by_cases hit : |f i-z| ≤ ε
  · have yes' : |g i-z/2| ≤ τ := Classical.byContradiction fun o => ex ⟨i,hi,hit,o⟩
    rw [band,band,yes hit,yes yes']
  rw [band,no hit]
  exact nn _

end
end LocalLaw
