import AtomScore

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! If the sum of activation probabilities diverges, either the
full test has unbounded variance, or arbitrarily large primes have
the largest possible period and their parity-restricted test does. -/

def rich (c : ℕ → Prop) : Prop :=
  ∀ H : ℝ, ∃ J : Finset ℕ, (∀ p ∈ J, Allowed p ∧ agrees c p) ∧
    H ≤ energy (labels c) J

def giant (p : ℕ) := Allowed p ∧ p^2 < 2*period p
def unbounded : Prop := ∀ D, ∃ p > D, giant p

lemma weight_nn (p : ℕ) : 0 ≤ weight p := by unfold weight;split <;> positivity

lemma weight_eq (ap : Allowed p) : weight p = prob (labels allIdx) p := by
  rw [weight,ite_eq_left (show Nat.Prime p ∧ 2 < p from ap),prob,all_size ap]
  rfl

lemma weight_sum (S : Finset ℕ) :
    ∑ p ∈ S, weight p = ∑ p ∈ S with Allowed p, prob (labels allIdx) p := by
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases ap : Allowed p
  · rw [ite_eq_left ap,weight_eq ap]
  rw [ite_eq_right ap,weight,ite_eq_right (show ¬(Nat.Prime p ∧ 2 < p) from ap)]

lemma small_giant (ap : Allowed p) (sm : ¬giant p) :
    weight p ≤ 2*variance (labels allIdx) p := by
  rw [weight_eq ap,variance]
  have h : 2*period p ≤ p^2 := le_of_not_gt fun t => sm ⟨ap,t⟩
  have pp := ap.1.pos
  have le : 2*prob (labels allIdx) p ≤ 1 := by
    rw [prob,all_size ap,← mul_div_assoc,div_le_one (by positivity)]
    exact_mod_cast h
  nlinarith [(prob_bounds (label_sub ap allIdx) pp).1]

lemma rich_or_large (no : ¬Summable weight) : rich allIdx ∨ unbounded := by
  by_cases b : unbounded
  · exact Or.inr b
  unfold unbounded at b
  push Not at b
  obtain ⟨D,hD⟩ := b
  left
  intro H
  by_contra! h
  apply no
  apply summable_of_sum_le (show 0 ≤ weight from weight_nn)
    (c:=(∑ p ∈ range (D+1), weight p)+2*H)
  intro S
  let J := S.filter fun p => D < p ∧ Allowed p
  have lo (p) (hp : p ∈ J) : D < p ∧ Allowed p := (mem_filter.mp hp).2
  have sm := h J (fun p hp => ⟨(lo p hp).2,all_agree p⟩)
  rw [← sum_filter_add_sum_filter_not S (fun p => D < p ∧ Allowed p),add_comm]
  refine add_le_add ?_ ?_
  · let V := S.filter fun p => ¬(D < p ∧ Allowed p)
    have eq : ∑ p ∈ V, weight p = ∑ p ∈ V with Allowed p, weight p := by
      apply (sum_subset (filter_subset ..) ?_).symm
      intro p hp out
      have t : ¬Allowed p := fun q => out (mem_filter.mpr ⟨hp,q⟩)
      rw [weight,ite_eq_right (show ¬(Nat.Prime p ∧ 2 < p) from t)]
    refine eq.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => weight_nn i))
    intro p hp
    obtain ⟨v,a⟩ := mem_filter.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt
      (fun gt => (mem_filter.mp v).2 ⟨gt,a⟩)))
  refine (sum_le_sum (s:=J) fun p hp => small_giant (lo p hp).2
    (hD p (lo p hp).1)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left sm.le (by norm_num)

lemma full_period (hp : giant p) : period p = p*(p-1) := by
  have pp := hp.1.1.pos
  have dv : period p ∣ p*(p-1) := by
    change Orders.ord (p^2) ∣ _
    apply Orders.ord_iff.mpr
    simpa [Nat.totient_prime_pow hp.1.1 (by decide : 0 < 2)] using
      Nat.ModEq.pow_totient ((coprime_two hp.1).pow_right 2)
  have low := hp.1.2
  have gt : 0 < p-1 := by omega
  exact (Nat.eq_of_dvd_of_lt_two_mul (by positivity) dv
    (lt_trans (by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) pp : p*(p-1) < p^2) hp.2)).symm

lemma even_period (hp : giant p) : 2 ∣ period p := by
  rw [full_period hp]
  exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (hp.1.1.even_sub_one hp.1.2.ne')) _

end
end LocalLaw
