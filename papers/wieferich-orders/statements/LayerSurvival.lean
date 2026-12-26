import CommonModulus

/-! Transfer a lower bound on the surviving fraction to the next layer.
The weight of a row may already discount overlap with a fixed initial sieve. -/
namespace FuturePair.Cooperate
open Finset ShiftGap Strip Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem step {s : Finset ℕ} {r n : ℕ} (hs : Good s) (pr : r.Prime)
    (w : ℕ → ℝ) (nn : ∀ q ∈ Strip.active s r, 0 ≤ w q)
    (price : ∀ t, rest s r ⊆ t → t ⊆ s →
      fraction t n ≤ fraction s n + ∑ q ∈ s \ t, w q)
    {G : ℝ} (ng : 0 ≤ G) (lower : G ≤ fraction (rest s r) n) :
    max 0 (G - (∑ q ∈ Strip.active s r, min G (r*w q))/r) ≤ fraction s n := by
  let A := Strip.active s r
  let u := A.filter (fun q => G ≤ r*w q)
  have sub : u ⊆ A := filter_subset ..
  have eq : ∑ q ∈ A, min G (r*w q) = u.card*G + r*∑ q ∈ A \ u, w q := by
    rw [← sum_sdiff sub,add_comm,mul_sum]
    congr 1
    · have e : ∑ q ∈ u, min G (r*w q) = ∑ _q ∈ u, G :=
        sum_congr rfl fun _ hp => min_eq_left (mem_filter.mp hp).2
      rw [e,sum_const,nsmul_eq_mul]
    · apply sum_congr rfl
      intro p hp
      obtain ⟨l,k⟩ := mem_sdiff.mp hp
      exact min_eq_right (le_of_not_ge fun ge => k (mem_filter.mpr ⟨l,ge⟩))
  have rp : 0 < (r:ℝ) := by exact_mod_cast pr.pos
  have zero := frac_nn s n
  refine max_le zero ?_
  rw [eq,sub_le_comm,le_div_iff₀ rp]
  by_cases few : u.card ≤ r
  · let t := rest s r ∪ u
    have small : t ⊆ s := by
      intro p hp
      rcases mem_union.mp hp with a|a
      · exact (mem_filter.mp a).1
      exact (mem_filter.mp (sub a)).1
    have ht : Good t := fun p hp => hs _ (small hp)
    have act : Strip.active t r = u := by
      ext p
      constructor
      · intro h
        obtain ⟨a,b⟩ := mem_filter.mp h
        exact (mem_union.mp a).resolve_left (fun m => (mem_filter.mp m).2 b)
      exact fun a => mem_filter.mpr ⟨mem_union_right _ a,(mem_filter.mp (sub a)).2⟩
    have re : rest t r = rest s r := by
      ext p
      constructor
      · intro h
        obtain ⟨a,b⟩ := mem_filter.mp h
        exact (mem_union.mp a).resolve_right (fun m => b (mem_filter.mp (sub m)).2)
      exact fun a => mem_filter.mpr ⟨mem_union_left _ a,(mem_filter.mp a).2⟩
    have diff : s \ t = A \ u := by
      ext p
      simp only [t,rest,A,Strip.active,mem_sdiff,mem_union,mem_filter]
      tauto
    have a := restore ht pr n
    rw [act,re] at a
    have b := price t subset_union_left small
    rw [diff] at b
    have pos := sub_nonneg.mpr ((div_le_one rp).mpr (by exact_mod_cast few : (u.card:ℝ) ≤ r))
    have c := (mul_le_mul_of_nonneg_right lower pos).trans (a.trans b)
    have f : (r:ℝ)*(G*(1-(u.card:ℝ)/r)) = r*G-u.card*G := by field_simp
    linarith [mul_le_mul_of_nonneg_left c rp.le]
  have p : 0 ≤ ∑ q ∈ A \ u, w q := sum_nonneg fun q h => nn _ (mem_sdiff.mp h).1
  have big : (r:ℝ) ≤ u.card := by exact_mod_cast le_of_not_ge few
  nlinarith

#print axioms step
end
end FuturePair.Cooperate
