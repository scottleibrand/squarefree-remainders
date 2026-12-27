import PackForce

namespace Pack
open Finset Real Filter
open scoped Classical Topology
noncomputable section
open MvPolynomial
variable {k n m r : ℕ}
open Defect
variable {S T : Finset ℕ} {u v : ℚ} {B δ ε : ℝ}

lemma squeeze {C L : ℝ} (dp : 0 < δ) (lp : 0 ≤ L)
    (gap : (1+δ/4)*(1+B)+1 < (k:ℝ)*(δ/2))
    (test : (k:ℝ)*L ≤ (1+δ/4)*(L + B*L + k*((1-δ)*L)) + C) :
    L ≤ C := by
  have gain := mul_le_mul_of_nonneg_right gap.le lp
  have a : 0 ≤ k*(δ/4 + δ^2/4)*L := by positivity
  linarith only [test,gain,a]

theorem budget (v : ABC) (B : ℝ) (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (S T : Finset ℕ) (a : ℕ → ℕ), 1 < n →
      weight S ≤ B*log n → Set.InjOn a ↑T →
      (∀ i ∈ T, 0 < a i ∧ a i < n ∧ Nat.Coprime (a i) n ∧
        (a i).primeFactors ⊆ S ∧ radicalLog (n-a i) ≤ (1-δ)*log n) →
      T.card ≤ D := by
  obtain ⟨k,big⟩ := exists_nat_gt (max 0 (((1+δ/4)*(1+B)+1)/(δ/2)))
  have kp : 0 < k := Nat.cast_pos.mp ((le_max_left ..).trans_lt big)
  have gap := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp ((le_max_right ..).trans_lt big)
  obtain ⟨P,nz,C,lim⟩ := v k kp (δ/4) (by positivity)
  obtain ⟨D,hD⟩ := exists_nat_gt (exp C)
  refine ⟨max (transform P).totalDegree D,?_⟩
  intro n S T a np price inj h
  rcases le_or_gt T.card (transform P).totalDegree with small|many'
  · exact small.trans (le_max_left ..)
  have cmp := force nz (by positivity : 0 < δ/4) lim np a price inj h many'
  have l := squeeze dp (log_nonneg (Nat.one_le_cast.mpr np.le)) gap cmp
  have bound := (exp_le_exp.mpr l).trans_lt hD
  rw [exp_log (by positivity)] at bound
  have sub : T.image a ⊆ range n := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (h i hi).2.1
  have t := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at t
  exact (t.trans (Nat.cast_lt.mp bound).le).trans (le_max_right ..)

#print axioms budget
end
end Pack
