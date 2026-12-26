import CoverGreedy

/-! Relate a long finite run of tests to the best periodic fraction.
One additive unit per prime is the only error that depends on the set. -/
namespace ShiftGap.Envelope
open Finset Real Rankin Filter
noncomputable section
open scoped Classical

theorem add_cost {s t : Finset ℕ} (hs : Good s) (n L : ℕ) :
    (count t n L:ℝ) ≤ count s n L +
      ((L:ℝ) * (∑ q ∈ s \ t, density q) + s.card) := by
  have sub : left t n L ⊆ left s n L ∪ (s \ t).biUnion (hits L n) := by
    intro i hi
    obtain ⟨rng,avoid⟩ := left_mem.mp hi
    by_cases free : ∀ q ∈ s, ¬ Hit q n (1+i)
    · exact mem_union.mpr (.inl (left_mem.mpr ⟨rng,free⟩))
    push Not at free
    obtain ⟨q,hq,hit⟩ := free
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,
      mem_sdiff.mpr ⟨hq,fun he => avoid q he hit⟩,mem_filter.mpr ⟨mem_range.mpr rng,hit⟩⟩))
  have card := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  calc
    _ ≤ count s n L + ∑ q ∈ s \ t, ((hits L n q).card:ℝ) := by
      unfold count;exact_mod_cast card
    _ ≤ _ := by
      apply add_le_add_right
      apply le_trans (sum_le_sum (fun q hq => hit_bound L n (hs q (mem_sdiff.mp hq).1)))
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      exact add_le_add le_rfl (Nat.cast_le.mpr (card_le_card sdiff_subset))

theorem common_bound {δ : ℝ} (pos : 0 < θ) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ {s : Finset ℕ}, Good s → ∀ n L : ℕ,
      (L:ℝ)*(θ-δ) ≤ count s n L + (s.card:ℝ) + C := by
  obtain ⟨t,ht,tail⟩ := small_tail pos hd
  refine ⟨cycle t,?_⟩
  intro s hs n L
  have ts : Good (s \ t) := fun q hq => hs q (mem_sdiff.mp hq).1
  have lo := mul_le_mul_of_nonneg_left (lower ht n) (Nat.cast_nonneg (α:=ℝ) L)
  have hi := mul_le_mul_of_nonneg_left (tail _ ts sdiff_disjoint.symm)
    (Nat.cast_nonneg (α:=ℝ) L)
  linarith [(interval ht n L).1,add_cost (t:=t) hs n L]

/-- A uniform finite-window lower bound for the number of tests left.
For arbitrarily many assigned primes we allow one extra hit per prime. -/
theorem uniform {γ : ℝ} (lt : γ < θ) :
    ∀ᶠ L : ℕ in atTop, ∀ (s : Finset ℕ), Good s → ∀ n : ℕ,
      (L:ℝ)*γ ≤ count s n L + (s.card:ℝ) := by
  by_cases z : γ ≤ 0
  · exact Eventually.of_forall (fun L s _ n =>
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) z).trans (by positivity))
  let δ := (θ-γ)/2
  have hd : 0 < δ := by unfold δ;linarith
  obtain ⟨C,bd⟩ := common_bound (by linarith : 0 < θ) hd
  obtain ⟨N,high⟩ := exists_nat_gt ((C:ℝ)/δ)
  filter_upwards [eventually_ge_atTop N] with L hl
  intro s hs n
  have big : (C:ℝ) ≤ L*δ := (div_le_iff₀ hd).mp (high.le.trans (Nat.cast_le.mpr hl))
  have a := bd hs n L
  unfold δ at a big
  linarith

theorem witness_count {γ : ℝ} (lt : γ < θ) :
    ∀ᶠ L : ℕ in atTop, ∀ s : Finset ℕ, Good s → ∀ n,
      (∀ i < L, Blocks s n (1+i)) → (L:ℝ)*γ ≤ s.card := by
  filter_upwards [uniform lt] with L bd
  intro s hs n h
  have emp : left s n L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨l,miss⟩ := left_mem.mp hi
    obtain ⟨q,hq,hit⟩ := h i l
    exact miss q hq hit
  simpa only [count,emp,card_empty,Nat.cast_zero,zero_add] using bd s hs n

end
end ShiftGap.Envelope
