import Order73

/-! Distinct rows can be forced to compete for the same surviving positions
even if they cover different residues of the final prime coordinate. -/
namespace FuturePair.ProjectedRows
open Finset
set_option maxHeartbeats 1500000

theorem commonCount {D t : ℕ} (S : Finset ℕ) (dv : t ∣ D)
    (bound : ∀ i ∈ S, i < D) (equal : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → t ∣ j-i)
    (pos : 0 < t) : S.card ≤ D/t := by
  rw [← card_range (D/t)]
  apply card_le_card_of_injOn (fun x => x/t)
  · intro i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
      (by rw [Nat.div_mul_cancel dv]; exact bound _ hi))
  intro i hi j hj e
  have rem : i%t=j%t := by
    rcases le_total i j with h|h
    · exact (Nat.modEq_iff_dvd' h).mpr (equal i hi j hj h)
    · exact ((Nat.modEq_iff_dvd' h).mpr (equal j hj i hi h)).symm
  change i/t=j/t at e
  exact (Nat.mod_add_div i t).symm.trans (by rw [rem,e,Nat.mod_add_div])

/-- Each projected row uses positions in one residue inside the same set H. -/
theorem together {H : Finset ℕ} {D m : ℕ} (t : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (bound : ∀ x ∈ H, x < D)
    (sub : ∀ i < m, P i ⊆ H)
    (dv : ∀ i < m, t i ∣ D) (pos : ∀ i < m, 0 < t i)
    (one : ∀ i < m, ∀ x ∈ P i, ∀ y ∈ P i, x ≤ y → t i ∣ y-x) :
    ∑ i ∈ range m, (P i).card ≤ H.card +
      ∑ j ∈ range m, ∑ i ∈ range j, D / Nat.lcm (t i) (t j) := by
  apply (Cooperate.repeatCount P m).trans
  apply Nat.add_le_add
  · apply card_le_card
    intro x hx
    obtain ⟨i,h,mem⟩ := mem_biUnion.mp hx
    exact sub i (mem_range.mp h) mem
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  have v := mem_range.mp hj
  have u := lt_trans (mem_range.mp hi) v
  apply commonCount _ (Nat.lcm_dvd (dv i u) (dv j v))
  · exact fun x h => bound _ (sub i u (mem_inter.mp h).1)
  · intro x hx y hy xy
    exact Nat.lcm_dvd (one i u x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 xy)
      (one j v x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 xy)
  · exact Nat.lcm_pos (pos i u) (pos j v)

open ShiftGap
/-- On a common multiple rD, at most one lift per projected address is hit. -/
theorem lifts {p r D n : ℕ} (hp : Allowed p) (d : r ∣ period p)
    (cop : r.Coprime D) (P : Finset ℕ)
    (inside : ∀ x ∈ P, x < r*D ∧ Hit p n x) :
    P.card = (P.image fun x => x%D).card := by
  symm
  apply card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨xb,xh⟩ := inside x hx
  obtain ⟨yb,yh⟩ := inside y hy
  have md := ((periodic hp).mp (Nat.ModEq.trans xh (Nat.ModEq.symm yh))).of_dvd d
  have equal : x ≡ y [MOD r*D] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨md,eq⟩
  unfold Nat.ModEq at equal
  rwa [Nat.mod_eq_of_lt xb,Nat.mod_eq_of_lt yb] at equal

/-- A projected set is contained in one residue class modulo t. -/
theorem residue {p t D n : ℕ} (hp : Allowed p) (d : t ∣ period p)
    (dv : t ∣ D) (P : Finset ℕ) (hits : ∀ x ∈ P, Hit p n x)
    {i j : ℕ} (hi : i ∈ P.image fun x => x%D) (hj : j ∈ P.image fun x => x%D)
    (ij : i ≤ j) : t ∣ j-i := by
  obtain ⟨x,hx,ex⟩ := mem_image.mp hi
  obtain ⟨y,hy,ey⟩ := mem_image.mp hj
  have md := ((periodic hp).mp (Nat.ModEq.trans (hits x hx) (Nat.ModEq.symm (hits y hy)))).of_dvd d
  have xi : x ≡ i [MOD D] := by rw [← ex];simp [Nat.ModEq]
  have yj : y ≡ j [MOD D] := by rw [← ey];simp [Nat.ModEq]
  exact (Nat.modEq_iff_dvd' ij).mp (((xi.of_dvd dv).symm.trans md).trans (yj.of_dvd dv))

/-- The overlap discount loses at most one unit per unit of gap increase,
    per group. Use at most r-F groups to transfer a lower gap. -/
theorem lowerGap {g G r F k loss L ordinary paid : ℝ}
    (le : g ≤ G) (few : k+F ≤ r)
    (free : ordinary ≤ F*(G-g)) (discount : L ≤ paid + k*(G-g))
    (needed : r*G ≤ loss + ordinary - paid) :
    r*g ≤ loss-L := by
  linarith [mul_le_mul_of_nonneg_right few (sub_nonneg.mpr le)]

#print axioms commonCount
#print axioms together
#print axioms lifts
#print axioms residue
#print axioms lowerGap
end FuturePair.ProjectedRows

namespace FuturePair.ProjectedRows
open Finset
/-- For a group, either a slot is missing or all its projections compete
    for the common surviving set. These give alternative upper bounds. -/
theorem groupedPrice {gain top cheapest nextValue gap overlap discount : ℝ}
    (missing : discount ≤ cheapest - nextValue)
    (together : discount ≤ top - gap - overlap)
    (used : gain ≤ top - cheapest + nextValue ∨ gain ≤ gap + overlap) :
    gain ≤ top - discount := by
  rcases used with h|h <;> linarith

/-- The only singleton branch that the final replay needs to reject. -/
theorem no113 {M : ℕ} (div : 28 ∣ M)
    (price : 128*112 ≤ 112*M) (gap : M*7682934515 ≤ 10^12) : False := by
  omega

/-- Verify the projected period of the ordinary supplier at 113. -/
theorem ordinary113 {p : ℕ} (eq : p=113) (hp : ShiftGap.Allowed p) :
    ShiftGap.period p / 113 = 28 := by
  subst p
  have div : ShiftGap.period 113 ∣ 3164 := by
    have e : 2^3164 ≡ 2^0 [MOD 113^2] := by decide +kernel
    exact Nat.modEq_zero_iff_dvd.mp ((ShiftGap.periodic hp).mp e)
  have neq (d : ℕ) (z : ¬ (2^d ≡ 2^0 [MOD 113^2])) : ¬ ShiftGap.period 113 ∣ d :=
    fun dv => z ((ShiftGap.periodic hp).mpr (Nat.modEq_zero_iff_dvd.mpr dv))
  have big := neq 1582 (by decide +kernel)
  have mid := neq 452 (by decide +kernel)
  have low := neq 28 (by decide +kernel)
  have every : ∀ i ∈ range 3165, i ∣ 3164 → ¬i ∣ 1582 → ¬i ∣ 452 → ¬i ∣ 28 → i = 3164 := by
    decide +kernel
  have bound := Nat.le_of_dvd (by decide : 0<3164) div
  rw [every (ShiftGap.period 113) (mem_range.mpr (by omega)) div big mid low]
#print axioms groupedPrice
#print axioms no113
#print axioms ordinary113
end FuturePair.ProjectedRows
