import LawCodes

/-! A uniform bound on the entire observed boundary term, including
its weights. No factor exponential in the number of offsets is paid. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma tally_bound (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    tally 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P n ≤
      if Large k R z n then (R:ℝ)^10 else 0 := by
  have e : tally 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P n =
      ∑ A ∈ lists P k R z H n, (2:ℝ)^A.card := by
    simp only [tally,lists,sum_filter,empty_union]
  rw [e]
  split
  · have u (A) (ha : A ∈ lists P k R z H n) : (2:ℝ)^A.card ≤ R := by
      obtain ⟨p,h,_⟩ := mem_filter.mp ha
      apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (late_size s h (pr.sub (mem_powerset.mp p))))
      exact_mod_cast (show 2^3 ≤ R from le_trans (by decide) s.big)
    apply (sum_le_sum u).trans
    rw [sum_const,nsmul_eq_mul,pow_succ (R:ℝ) 9]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_card s pr cap lo hi) (by positivity)
  next no =>
    have e : lists P k R z H n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨p,h,g⟩ := mem_filter.mp ha
      exact no (cases s cap lo hi h (pr.sub (mem_powerset.mp p)) g)
    simp [e]

lemma excess (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (vscale : z ≤ 709*k) (lo : ∀ a ∈ H, R^z*a < b) (hi : b+N ≤ R^(709*k)+1) :
    spill 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P b (range N) ≤ (R:ℝ)^(423*k+42) := by
  let I := (range N).filter (fun i => Large k R z (b+i))
  have u (i) (hi' : i ∈ range N) : b+i ≤ R^(709*k) := by have := mem_range.mp hi';omega
  have size : I.card ≤ R^(423*k+32) := by
    have inj : Set.InjOn (fun i => b+i) ↑I := fun _ _ _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injOn inj]
    apply large s vscale
    · rintro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact u i (mem_filter.mp hi).1
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hi).2
  unfold spill
  apply (sum_le_sum (s:=range N) (fun i h => tally_bound s pr cap
    (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..)) (u i h))).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (I.card:ℝ) ≤ (R:ℝ)^(423*k+32) := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (R:ℝ)^10)).trans_eq (by rw [← pow_add])

end
end PairBound.Law
