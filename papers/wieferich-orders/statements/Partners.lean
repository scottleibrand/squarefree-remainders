import ProjectedRows

namespace FuturePair.Partners
open Finset

/-- On a full common period, test either all earlier holes or the subset
in a particular projected residue. At most one free row is allowed. -/
theorem pressure {ι : Type} (s : Finset ι) (P : ι → Finset ℕ)
    (H F : Finset ℕ) (r : ℕ)
    (cover : H ⊆ F ∪ s.biUnion P) (free : r * (H ∩ F).card ≤ H.card) :
    (r-1)*H.card ≤ ∑ i ∈ s, r * (H ∩ P i).card := by
  have incl : H ⊆ (H ∩ F) ∪ s.biUnion (fun i => H ∩ P i) := by
    intro x hx
    rcases mem_union.mp (cover hx) with hf|hp
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hf⟩)
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,h⟩⟩)
  have a := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le) _))
  have b := Nat.mul_le_mul_left r a
  rw [Nat.mul_add] at b
  rw [← mul_sum,Nat.sub_mul,one_mul]
  omega

/-- A partner of period r*u in a target residue modulo t. -/
theorem intersection {r t u D : ℕ} (A : Finset ℕ)
    (pos : 0 < r * Nat.lcm t u) (dv : r * Nat.lcm t u ∣ D)
    (cop : Nat.Coprime t r) (bound : ∀ x ∈ A, x < D)
    (diff : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → t ∣ y-x ∧ r*u ∣ y-x) :
    A.card ≤ D / (r * Nat.lcm t u) := by
  apply ProjectedRows.commonCount A dv bound _ pos
  intro x hx y hy h
  obtain ⟨a,b⟩ := diff x hx y hy h
  obtain ⟨k,hk⟩ := dvd_trans (dvd_mul_right r u) b
  rw [hk] at a b ⊢
  have pr : 0 < r := Nat.pos_of_mul_pos_right pos
  exact Nat.mul_dvd_mul_left r (Nat.lcm_dvd (cop.dvd_of_dvd_mul_left a)
    (Nat.dvd_of_mul_dvd_mul_left pr b))

/-- Both demands must be met by the same selection of partners. -/
theorem joint {ι : Type} (s : Finset ι) (W C : ι → ℝ)
    {R g x a z : ℝ} (nonneg : 0 ≤ a)
    (global : R*g ≤ ∑ i ∈ s, W i) (localBound : R*x ≤ ∑ i ∈ s, C i)
    (budget : (∑ i ∈ s, (4*C i + a*W i)) ≤ z) :
    4*R*x ≤ z-a*R*g := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at budget
  linarith [mul_le_mul_of_nonneg_left global nonneg]

#print axioms pressure
#print axioms intersection
#print axioms joint
end FuturePair.Partners

namespace FuturePair.Partners
/-- At the B budget of 1607 with 112 paid rows and the ordinary 113
row, the common modulus is first forced to 140. -/
theorem force140 {M : ℕ} (ord : 28 ∣ M) (lower : 128*112 ≤ 112*M)
    (gap : 7106263479*M ≤ 10^12) : M = 140 := by omega

/-- At 140 the only divisors t with 113*t above the excluded range
are 14, 20, 28, 35, 70 and 140. -/
theorem choices {t : ℕ} (dv : t ∣ 140) (big : 1228 < 113*t) :
    t=14 ∨ t=20 ∨ t=28 ∨ t=35 ∨ t=70 ∨ t=140 := by
  have test : ∀ i ∈ Finset.range 141, i ∣ 140 → 1228 < 113*i →
      i=14 ∨ i=20 ∨ i=28 ∨ i=35 ∨ i=70 ∨ i=140 := by decide +kernel
  have h := Nat.le_of_dvd (by decide : 0<140) dv
  exact test t (Finset.mem_range.mpr (by omega)) dv big

#print axioms force140
#print axioms choices
end FuturePair.Partners
