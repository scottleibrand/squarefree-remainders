import FirstWeightsWait

/-! Taking t to infinity recovers the density for failure at every
legal positive exponent. There is no interchange of unbounded sums. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}

open ZeroStatement (loss)

lemma long_cycle (B m : ℕ) : ∃ T, m < T ∧ cycle B T := by
  have cy := common_cycle B
  let L := (modulus B).totient
  refine ⟨L*(m+1),Nat.le_mul_of_pos_left _ cy.1,mul_pos cy.1 (by omega),?_⟩
  intro p pr o le
  rw [pow_mul]
  have e := (cy.2 p pr o le).pow (m+1)
  rwa [one_pow] at e

lemma fixed (br : NoHit.bracketed 1 a z) (low : 2 ≤ B) (cy : cycle B T) :
    prediction B T ≤ a ∧ a ≤ prediction B T + loss B := by
  have v := br B T low cy
  rw [NoHit.early_eq cy,← complete cy] at v
  exact ⟨v.1,v.2.1⟩

lemma goes (ok : weights D) (br : NoHit.bracketed 1 a z) : Tendsto D atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨B,lb,l⟩ := (NoHit.small ep).exists
  let L := (modulus B).totient
  have cy : cycle B L := common_cycle _
  filter_upwards [eventually_ge_atTop L] with t ge
  obtain ⟨T,big,c⟩ := long_cycle B t
  have upper := (decreasing ok ge).trans ((ok L).2.2.2.2 B lb).2
  have lower := (((ok T).2.2.2.2 B lb).1).trans (decreasing ok big.le)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [upper,lower,(fixed br lb cy).1,(fixed br lb c).2,l]

lemma partial_limit (ok : weights D) (m : ℕ) :
    Tendsto (fun B => partialMean (prediction B) m) atTop (𝓝 (partialMean D m)) := by
  apply tendsto_finsetSum
  intro i _
  exact ((ok (i+1)).1).div_const _

lemma finite_tail (ok : weights D) (one : NoHit.bracketed 1 a z) (zero : NoHit.bracketed 0 v b)
    (m : ℕ) (lb : 2 ≤ B) :
    a/(2:ℝ)^m ≤ b - partialMean (prediction B) m + loss B / (2:ℝ)^m ∧
    b - partialMean (prediction B) m ≤ D (m+1)/(2:ℝ)^m + loss B := by
  obtain ⟨T,lt,cy⟩ := long_cycle B m
  obtain ⟨l,u⟩ := finite_bounds B lt
  have c := zero B T lb cy
  have d := div_le_div_of_nonneg_right (fixed one lb cy).2
    (show (0:ℝ) ≤ 2^m by positivity)
  rw [add_div] at d
  have e := div_le_div_of_nonneg_right (((ok (m+1)).2.2.2.2 B lb).1)
    (show (0:ℝ) ≤ 2^m by positivity)
  constructor <;> linarith only [l,u,c.2.2.1,c.2.2.2,d,e]

#print axioms goes
#print axioms finite_tail

end
end FirstWeights
