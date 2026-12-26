import PairFullScale

/-! Rebase one observation to the top of the interval. It suffices
to preserve hit membership for each prime, even if folding identifies
two centers. The test itself stays on the original residues. -/
namespace PairFull
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section
variable {P H S : Finset ℕ} {k R T Y b N X n a c B : ℕ} {F : Test}

lemma rebase (nx : n ≤ X) (ax : a ≤ X) (q : ℕ) :
    fold X n a ≡ X [MOD q] ↔ a ≡ n [MOD q] := by
  have f : fold X n a ≤ X := Nat.sub_le _ _
  rw [Nat.modEq_iff_dvd' f]
  unfold fold
  rw [Nat.sub_sub_self (by omega : n-a+(a-n) ≤ X)]
  rcases le_total a n with h|h
  · rw [Nat.modEq_iff_dvd' h, Nat.sub_eq_zero_of_le h,add_zero]
  rw [Nat.sub_eq_zero_of_le h,zero_add,← Nat.modEq_iff_dvd' h]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

lemma tally_eq (P : Finset ℕ) (nx : n ≤ X) (small : ∀ a ∈ H, a ≤ X) :
    tally 2 (mask 1 H) T Y ∅ P n =
    tally 2 (mask 1 (H.image (fold X n))) T Y ∅ P X := by
  have same (q) : X%(q^2) ∈ mask 1 (H.image (fold X n)) q ↔ n%(q^2) ∈ mask 1 H q := by
    simp only [mask,mem_image,one_mul,exists_exists_and_eq_and]
    constructor
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,(rebase nx (small a ha) _).mp e⟩
    rintro ⟨a,ha,e⟩
    exact ⟨a,ha,(rebase nx (small a ha) _).mpr e⟩
  unfold tally
  refine sum_congr rfl ?_
  intro U _
  apply if_congr _ rfl rfl
  simp only [present,same]

lemma local_cost (s : Grid T Y R) (pr : Primes P) (cap : H.card ≤ R)
    (small : ∀ a ∈ H, a ≤ R^(Y+T)) (nx : n ≤ R^(Y+T)) (ok : ∀ a ∈ H, a ≠ n) :
    tally 2 (mask 1 H) (R^T) (R^Y) ∅ P n ≤
      if observed T Y R (R^(Y+T)) n H then (R:ℝ)^10 else 0 := by
  rw [tally_eq P nx small]
  apply Far.tally_bound s pr (card_image_le.trans cap) _ le_rfl
  intro z hz
  obtain ⟨a,am,rfl⟩ := mem_image.mp hz
  have := ok a am
  have := small a am
  unfold fold
  omega

lemma overflow (s : Ready T Y R) (ratio : ((Y:ℝ)+T)*(5/8:ℝ) = Y)
    (pr : Primes P) (cap : H.card ≤ R)
    (small : ∀ a ∈ H, a ≤ R^(Y+T)) (ok : ∀ a ∈ H, a < b ∨ b+N ≤ a)
    (hi : b+N ≤ R^(Y+T)+1) :
    spill 2 (mask 1 H) (R^T) (R^Y) ∅ P b (range N) ≤ (R:ℝ)^(Y+21) := by
  let I := (range N).filter (fun i => observed T Y R (R^(Y+T)) (b+i) H)
  have u (i) (hi' : i ∈ range N) : b+i ≤ R^(Y+T) := by have := mem_range.mp hi';omega
  have size : I.card ≤ R^(Y+11) := by
    have inj : Set.InjOn (fun i => b+i) ↑I := fun _ _ _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injOn inj]
    apply gather s ratio cap small
    · intro n hn
      obtain ⟨i,m,rfl⟩ := mem_image.mp hn
      exact u i (mem_filter.mp m).1
    intro n hn
    obtain ⟨i,m,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp m).2
  unfold spill
  apply (sum_le_sum (s:=range N) (fun i h => local_cost s.1 pr cap small (u i h)
    (fun a ha => by have := ok a ha;have := mem_range.mp h;omega))).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (I.card:ℝ) ≤ (R:ℝ)^(Y+11) := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (R:ℝ)^10)).trans_eq (by rw [← pow_add])

#print axioms overflow
end
end PairFull
