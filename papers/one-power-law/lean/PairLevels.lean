import PairMap
import PairTau

/-! The number of points in a bin, given a rational approximant.
The signed cubic levels are controlled by one integer of bounded size. -/
namespace PairBound
open Finset
open scoped Classical
noncomputable section

def signed (n : ℕ) : Finset ℤ :=
  n.divisors.image (fun i : ℕ => (i:ℤ)) ∪ n.divisors.image (fun i : ℕ => -(i:ℤ))

lemma onlist {n k : ℤ} (hn : n ≠ 0) (h : k ∣ n) : k ∈ signed n.natAbs := by
  have t := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr hn⟩
  rcases (Int.natAbs_eq_iff (a:=k)).mp rfl with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,t,e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,t,e.symm⟩)

lemma signed_card (n : ℕ) : (signed n).card ≤ 2*n.divisors.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

variable {ι : Type} {p : ι → Point} {S : Finset ι} {a h : ℤ} {b W D Z R : ℕ} {rev : Bool}

theorem levels (inj : simple p S) (inj' : simple (Point.swap ∘ p) S)
    (f : flat p S) (g : wedges p S Z) (nz : h ≠ 0) (small : h.natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn rev (p i) = h) (rp : 1 ≤ R) (τ : tauCap (Z^15) R)
    (bp : 0 < b) (cop : IsCoprime (b:ℤ) a)
    (rangeV : ∀ i ∈ S, 0 ≤ (p i).v ∧ (p i).v ≤ W)
    (lines : ∀ i ∈ S, |line a b (p i)| ≤ D) :
    S.card ≤ 2*R*((2*D+1)*3 + (W/b+1)) := by
  by_cases n : 2 < S.card
  · obtain ⟨m,mn,ms,mm⟩ := link n inj inj' f g
    let N := h^3*m.det^2
    have nn : N ≠ 0 := by unfold N; exact mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ mn)
    have smallN : N.natAbs ≤ Z^15 := by
      rw [show Z^15 = Z^3*(Z^6)^2 by ring]
      simp only [N,Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left small _) (Nat.pow_le_pow_left ms _)
    let F := fun i => (m.cubic rev).eval (p i).u (p i).v
    have fd (i : ι) (hi : i ∈ S) : F i ∣ N := divides (mm i hi) (eq i hi)
    have map : Set.MapsTo F ↑S ↑(signed N.natAbs) := fun i hi => onlist nn (fd i hi)
    rw [card_eq_sum_card_fiberwise map]
    apply le_trans (b:=∑ _ ∈ signed N.natAbs, ((2*D+1)*3 + (W/b+1)))
    · apply sum_le_sum
      intro k _
      let T := S.filter (fun i => F i = k)
      rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
      · change T.card ≤ _
        simp [e]
      have sub : T ⊆ S := filter_subset ..
      have kn : k ≠ 0 := by
        rw [← (mem_filter.mp hi).2]
        exact ne_zero_of_dvd_ne_zero nn (fd i (sub hi))
      exact fiber (f:=m.cubic rev) (p:=p) (fun i l j r => inj i (sub l) j (sub r))
        bp kn cop (fun i h => rangeV i (sub h)) (fun i h => lines i (sub h))
        (fun _ h => (mem_filter.mp h).2)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((signed_card _).trans
      (Nat.mul_le_mul_left _ (τ _ (Int.natAbs_ne_zero.mpr nn) smallN)))
  exact (le_of_not_gt n).trans ((Nat.le_mul_of_pos_right 2 rp).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

end
end PairBound
