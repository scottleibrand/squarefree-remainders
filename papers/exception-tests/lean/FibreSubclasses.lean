import FibreDensity

/-! Partition a reduced class into reduced lifts by powers of two. Different lifts may choose different dyadic windows. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma below_lift (lt : a < m) (iB : i < B) : a+i*m < B*m := by
  have h := Nat.mul_le_mul_right m iB
  rw [Nat.succ_mul] at h
  omega

lemma same_class (i m a : ℕ) : a+i*m ≡ a [MOD m] := by
  simp

lemma lifted_count (S : ℕ → Prop) (lt : a < m) (X B : ℕ) :
    (∑ i ∈ range B, ((drawn S X (B*m) (a+i*m)).card:ℝ)) ≤ (drawn S X m a).card := by
  have d : Set.PairwiseDisjoint ↑(range B) (fun i => drawn S X (B*m) (a+i*m)) := by
    intro i hi j hj e
    refine disjoint_left.mpr ?_
    intro n hn hm
    have z := (mem_filter.mp hn).2.2.symm.trans (mem_filter.mp hm).2.2
    have t := z.eq_of_lt_of_lt (below_lift lt (mem_range.mp hi)) (below_lift lt (mem_range.mp hj))
    exact e (Nat.mul_right_cancel (by omega : 0 < m) (Nat.add_left_cancel t))
  rw [← Nat.cast_sum,← card_biUnion d]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
  obtain ⟨r,h,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨r,h,(e.of_mul_left B).trans (same_class ..)⟩

def proportion (S : ℕ → Prop) (m a k : ℕ) :=
    (drawn S (2^k) m a).card/(2:ℝ)^k

lemma regroup (S : ℕ → Prop) (lt : a < m) (L B : ℕ) :
    (∑ i ∈ range B, ∑ k ∈ scales L, proportion S (B*m) (a+i*m) k) ≤
    ∑ k ∈ scales L, proportion S m a k := by
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold proportion
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (lifted_count S lt _ _) (by positivity)

theorem windows (h : windowInput) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m a : ℕ, 36 ∣ m → 0 < m → m ≤ 36*(tenth L)^2 →
      a < m → a.Coprime m →
      1/(m:ℝ) ≤ size L ε * ∑ k ∈ scales L, proportion Nat.Prime m a k := by
  filter_upwards [scaled h ep,eventually_ge_atTop 30] with L main big
  intro m a d mp lim lt co
  obtain ⟨j,b,near⟩ := amplify big mp lim
  let B := 2^j
  have bp : 0 < B := by unfold B;positivity
  let q := B*m
  have all (i : ℕ) (hi : i ∈ range B) :
      1 ≤ size L ε*q * ∑ k ∈ scales L, proportion Nat.Prime q (a+i*m) k := by
    have u := (Nat.coprime_add_mul_right_left a m i).mpr co
    have two := u.of_dvd_right (dvd_trans (by decide : 2 ∣ 36) d)
    have v : (a+i*m).Coprime q := (two.pow_right j).mul_right u
    obtain ⟨k,hk,w⟩ := main q _ b near (below u d) (below_lift lt (mem_range.mp hi)) v
    have g := size_pos L ε
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=proportion Nat.Prime q (a+i*m)) (fun _ _ => by unfold proportion;positivity) hk)
      (by positivity))
    rw [proportion,← mul_div_assoc]
    exact (one_le_div (by positivity)).mpr w
  have e := sum_le_sum all
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,←mul_sum] at e
  have v := e.trans (mul_le_mul_of_nonneg_left (regroup Nat.Prime lt L B)
    (mul_nonneg (size_pos ..).le (by positivity)))
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (B:ℝ))
  rw [mul_one]
  exact v.trans_eq (by unfold q;rw [Nat.cast_mul];ring)

end
end ShiftGap.Price.Fibre
