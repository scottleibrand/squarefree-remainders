import AtomEmpty

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Positive mass at 1 when the activation sum converges. -/

lemma finite_lower (hs : ∀ p ∈ S, Allowed p) :
    1-(∑ p ∈ S, weight p) ≤ ∏ p ∈ S, (1-weight p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S out ih =>
    have l := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have r := sub_nonneg.mpr (weight_lt (hs p (mem_insert_self ..))).le
    rw [sum_insert out,prod_insert out]
    apply le_trans _ (mul_le_mul_of_nonneg_left l r)
    linarith only [mul_nonneg (weight_nn p) (sum_nonneg (s:=S) (fun q _ => weight_nn q))]

lemma product_floor (su : Summable weight) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ B ≥ D, c ≤ ∏ p ∈ primes B, (1-weight p) := by
  obtain ⟨J,h⟩ := summable_iff_vanishing_norm.mp su (1/2) (by norm_num)
  let D := J.sup id
  let R := ∏ p ∈ primes D, (1-weight p)
  have rp : 0 < R := prod_pos fun p hp => sub_pos.mpr (weight_lt (prime_mem.mp hp).1)
  refine ⟨(1/2)*R,by positivity,D,?_⟩
  intro B ge
  have sub : primes D ⊆ primes B := fun p hp =>
    prime_mem.mpr ⟨(prime_mem.mp hp).1,(prime_mem.mp hp).2.trans ge⟩
  have dis : Disjoint (primes B \ primes D) J := disjoint_left.mpr (by
    intro p hp hj
    obtain ⟨q,out⟩ := mem_sdiff.mp hp
    exact out (prime_mem.mpr ⟨(prime_mem.mp q).1,le_sup (f:=id) hj⟩))
  have ll := h _ dis
  rw [norm_of_nonneg (sum_nonneg fun p _ => weight_nn p)] at ll
  rw [← prod_sdiff sub]
  apply mul_le_mul_of_nonneg_right _ rp.le
  refine le_trans ?_ (finite_lower fun _ hp => (prime_mem.mp (mem_sdiff.mp hp).1).1)
  linarith only [ll]

theorem finite_one (su : Summable weight) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ B ≥ D, ∀ T : ℕ, 0 < T →
      ∀ ε : ℝ, 0 < ε → c ≤ freq B T allIdx 1 ε := by
  obtain ⟨c,cp,D,b⟩ := product_floor su
  refine ⟨c,cp,D,?_⟩
  intro B ge T tp ε ep
  have mp := modulus_pos B
  rw [freq,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (b B ge) (by positivity : 0 ≤ (modulus B:ℝ))).trans ?_
  rw [← idle_product (Subset.rfl : primes B ⊆ primes B)]
  apply sum_le_sum
  intro n _
  by_cases ok : idle (primes B) n
  · rw [yes ok,idle_one ok tp,band,yes (by simpa using ep.le : |(1:ℝ)-1| ≤ ε)]
  rw [no ok]
  exact nn _

end
end LocalLaw
