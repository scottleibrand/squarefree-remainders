import FibreSubclasses

/-! Sum the normalized counts and retain one common dyadic scale with a large first moment. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma earlier (kl : k ≤ L) (hs : permitted s) (S : ℕ → Prop) (c : ℕ) :
    (∑ a ∈ G c L s, (drawn S (2^k) (M s) a).card) ≤ ((losses S c k).filter (holds c L s)).card := by
  have d : Set.PairwiseDisjoint ↑(G c L s) (drawn S (2^k) (M s)) := by
    intro a ha b hb e
    refine disjoint_left.mpr ?_
    intro n hn hm
    have z := (mem_filter.mp hn).2.2.symm.trans (mem_filter.mp hm).2.2
    exact e (z.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hb).1))
  rw [← card_biUnion d]
  apply card_le_card
  intro n hn
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hn
  obtain ⟨hx,sample,eq⟩ := mem_filter.mp h
  have u : holds c L s n := by
    unfold holds
    rw [show n%M s = a from Eq.trans eq (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1))]
    exact ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,sample,lose hs u ((mem_Ioc.mp hx).2.trans (Nat.pow_le_pow_right (by decide) kl))⟩,u⟩

def score (S : ℕ → Prop) (c L k : ℕ) : ℝ :=
  ∑ s ∈ menu (tenth L), ∑ a ∈ G c L s, proportion S (M s) a k

lemma score_pos (S : ℕ → Prop) (c L k : ℕ) : 0 ≤ score S c L k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold proportion;positivity

lemma score_bound (S : ℕ → Prop) (c : ℕ) (kl : k ≤ L) :
    score S c L k * (2:ℝ)^k ≤ ∑ n ∈ losses S c k, votes c L (tenth L) n := by
  unfold score votes
  rw [sum_mul,sum_comm (s:=losses S c k)]
  apply sum_le_sum
  intro s hs
  rw [sum_mul,sum_boole]
  simp only [proportion,div_mul_cancel₀ _ (show (2:ℝ)^k ≠ 0 by positivity),← Nat.cast_sum]
  exact Nat.cast_le.mpr (earlier kl (mem hs).1 S c)

lemma all_scores (h : windowInput) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ c : ℕ, mass c L (tenth L) ≤
      size L ε * ∑ k ∈ scales L, score Nat.Prime c L k := by
  filter_upwards [windows h ep] with L good
  intro c
  unfold mass score
  rw [sum_comm (s:=scales L),mul_sum]
  apply sum_le_sum
  intro s hs
  have ps := (mem hs).1
  have e : (G c L s).card/(M s:ℝ) = ∑ _ ∈ G c L s, 1/(M s:ℝ) := by
    rw [sum_const,nsmul_eq_mul];ring
  rw [e,sum_comm (s:=scales L),mul_sum]
  apply sum_le_sum
  intro a ha
  exact good _ _ (dvd_mul_right ..) (pos ps)
    (by rw [M,mod_eq];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem hs).2.2.le _))
    (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2.2.1

lemma whole_scale (big : 30 ≤ L) : L ∈ scales L := by
  have a : (tenth L)^3 ≤ 2^L := by
    rw [tenth,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),a,?_⟩
  have e := size_mono L (show (211:ℝ)/250 ≤ 1 by norm_num)
  unfold size at e ⊢
  rw [rpow_one] at e
  linarith [show (0:ℝ) < 2^L by positivity]

theorem common_scale (h : windowInput) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ c : ℕ, ∃ k ∈ scales L,
      mass c L (tenth L)*(2:ℝ)^k ≤
        size L (2*ε) * ∑ n ∈ losses Nat.Prime c k, votes c L (tenth L) n := by
  filter_upwards [all_scores h ep,overhead ep,eventually_ge_atTop 30] with L all b big
  intro c
  obtain ⟨k,hk,mx⟩ := exists_max_image (scales L) (score Nat.Prime c L) ⟨L,whole_scale big⟩
  have kl := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have cnt : ((scales L).card:ℝ) ≤ size L ε := by
    have u := card_le_card (show scales L ⊆ range (L+1) from filter_subset ..)
    rw [card_range] at u
    apply (Nat.cast_le.mpr u).trans
    push_cast
    linarith
  have sub := sum_le_card_nsmul _ _ _ mx
  rw [nsmul_eq_mul] at sub
  have lt := sub.trans (mul_le_mul_of_nonneg_right cnt (score_pos ..))
  have r := (all c).trans (mul_le_mul_of_nonneg_left lt (size_pos ..).le)
  refine ⟨k,hk,?_⟩
  apply (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (2:ℝ)^k)).trans
  rw [two_mul,add,← mul_assoc (size L ε),mul_assoc]
  exact mul_le_mul_of_nonneg_left (score_bound _ _ kl) (mul_nonneg (size_pos ..).le (size_pos ..).le)

end
end ShiftGap.Price.Fibre
