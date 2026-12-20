import GapEscape

/-! Escape in a short interval when the product of the moduli is bounded.
The input is indexed, so repeated moduli and duplicate classes are allowed. -/
namespace WeightedGap
open Finset Real
noncomputable section
open scoped Classical

variable {ι : Type*} {I : Finset ι}

def primesOf (I : Finset ι) (p : ι → ℕ) := I.image p
def projected (I : Finset ι) (p : ι → ℕ) (c : ι → Digit) : Groups :=
  fun q => (I.filter (fun i => p i = q)).image c

theorem projected_cost {p : ι → ℕ} {c : ι → Digit} {d : ι → ℕ}
    (pos : ∀ i ∈ I, 0 < d i) (pr : ∀ i ∈ I, (p i).Prime)
    (div : ∀ i ∈ I, p i ^ (c i).j ∣ d i) :
    Cost (primesOf I p) (projected I p c) ≤ ∑ i ∈ I, log (d i:ℝ) := by
  let Q := primesOf I p
  calc
    _ ≤ ∑ q ∈ Q, ∑ i ∈ I.filter (fun i => p i = q), log (d i:ℝ) := by
      apply sum_le_sum
      intro q _
      let J := I.filter (fun i => p i = q)
      have le : depthSum (projected I p c q) ≤ ∑ i ∈ J, (c i).j :=
        sum_image_le_of_nonneg (f:=Digit.j) (by intros;omega)
      calc
        _ ≤ ((∑ i ∈ J, (c i).j):ℝ) * log q :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le) (log_natCast_nonneg _)
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro i hi
          obtain ⟨mem,eq⟩ := mem_filter.mp hi
          rw [← eq,← log_pow]
          have h := (pr i mem).pos
          exact log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd (pos i mem) (div i mem))
    _ = _ := sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi) _

theorem escape_log {u t : ℕ} (b : ℕ) {d v : ι → ℕ}
    (hu : 3 ≤ u) (pos : ∀ i ∈ I, 0 < d i)
    (miss : ∀ i ∈ I, ¬ t ≡ v i [MOD d i])
    (budget : ∑ i ∈ I, log (d i:ℝ) ≤ 2*(u:ℝ)^2*log u) :
    ∃ j < gap u, ∀ i ∈ I, ¬ (b+j) ≡ v i [MOD d i] := by
  have proj (i : ι) (hi : i ∈ I) := project (pos i hi) (miss i hi)
  let _ : Nonempty Digit := ⟨⟨0,0⟩⟩
  choose! p c h using proj
  let Q := primesOf I p
  let F := projected I p c
  have pr : ∀ q ∈ Q, q.Prime := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (h i hi).1
  have valid : ∀ q ∈ Q, ∀ e ∈ F q, e.valid t q := by
    intro q _ e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨mem,rfl⟩ := mem_filter.mp hi
    exact (h i mem).2.1
  have cost : Cost Q F ≤ _ := projected_cost pos (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).2.2.1)
  obtain ⟨j,hj,avoid⟩ := digit_escape b hu pr valid (cost.trans budget)
  refine ⟨j,hj,?_⟩
  intro i hi bad
  exact avoid (p i) (mem_image_of_mem p hi) ⟨c i,
    mem_image_of_mem c (mem_filter.mpr ⟨hi,rfl⟩),(h i hi).2.2.2 _ bad⟩

/-- Explicit product version, convenient for applications in elementary number theory. -/
theorem escape_product {u t : ℕ} (b : ℕ) {d v : ι → ℕ}
    (hu : 3 ≤ u) (pos : ∀ i ∈ I, 0 < d i)
    (miss : ∀ i ∈ I, ¬ t ≡ v i [MOD d i])
    (budget : ∏ i ∈ I, d i ≤ u^(2*u^2)) :
    ∃ j < u^(100*u), ∀ i ∈ I, ¬ (b+j) ≡ v i [MOD d i] := by
  apply escape_log b hu pos miss
  have pr : ∀ i ∈ I, 0 < (d i:ℝ) := fun i hi => by exact_mod_cast pos i hi
  have le : ∏ i ∈ I, (d i:ℝ) ≤ (u:ℝ)^(2*u^2) := by
    rw [← Nat.cast_prod];exact_mod_cast budget
  have logle := log_le_log (prod_pos pr) le
  rw [log_prod (fun i hi => (pr i hi).ne'),log_pow] at logle
  push_cast at logle
  exact logle

/-- Integer intervals and arbitrary integer representatives, by a common period. -/
theorem escape_integer {u : ℕ} {t : ℤ} (b : ℤ) {d : ι → ℕ} {v : ι → ℤ}
    (hu : 3 ≤ u) (pos : ∀ i ∈ I, 0 < d i)
    (miss : ∀ i ∈ I, ¬ t ≡ v i [ZMOD (d i:ℤ)])
    (budget : ∏ i ∈ I, d i ≤ u^(2*u^2)) :
    ∃ j < u^(100*u), ∀ i ∈ I, ¬ b+(j:ℤ) ≡ v i [ZMOD (d i:ℤ)] := by
  let D := ∏ i ∈ I, d i
  have hD : (D:ℤ) ≠ 0 := by exact_mod_cast (prod_pos pos).ne'
  let R (x : ℤ) := (x%(D:ℤ)).toNat
  have red (x : ℤ) (i : ι) (hi : i ∈ I) : (R x:ℤ) ≡ x [ZMOD (d i:ℤ)] := by
    unfold R
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hD)]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d hi))
      (Int.emod_emod _ _)
  have nc : ∀ i ∈ I, ¬ R t ≡ R (v i) [MOD d i] := by
    intro i hi bad
    exact miss i hi ((red t i hi).symm.trans ((Int.natCast_modEq_iff.mpr bad).trans
      (red (v i) i hi)))
  obtain ⟨j,hj,avoid⟩ := escape_product (R b) hu pos nc budget
  refine ⟨j,hj,?_⟩
  intro i hi bad
  apply avoid i hi
  rw [← Int.natCast_modEq_iff,Int.natCast_add]
  exact ((red b i hi).add_right _).trans (bad.trans (red (v i) i hi).symm)

end
end WeightedGap
