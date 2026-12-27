import SmoothCopies

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section

/-- Number of positions left using all the rows with periods ≤ z. -/
def vacancies (d a : ℕ → ℕ) (F : Finset ℕ) (z H : ℕ) :=
  ((range H).filter (fun t => ∀ i ∈ F, d i ≤ z → ¬ t ≡ a i [MOD d i])).card

def rest (d : ℕ → ℕ) (F : Finset ℕ) (z y : ℕ) :=
  F.filter (fun i => z < d i ∧ (d i).primeFactors ⊆ past y)

lemma exact_count (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ t ∈ S, flag (P t) = ((S.filter P).card : ℝ) := by
  rw [←sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : P i <;> simp [g]

lemma spot {d H : ℕ} (pos : 0 < d) (per : d ∣ H) (a : ℕ) :
    ∑ t ∈ range H, flag (t ≡ a [MOD d]) ≤ (H:ℝ) * (d:ℝ)⁻¹ := by
  obtain ⟨k,rfl⟩ := per
  have c : ((range (d*k)).filter (fun t => t ≡ a [MOD d])).card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun t => t/d)
    · intro t ht
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul pos,mul_comm]
      exact mem_range.mp (mem_filter.mp ht).1
    intro t ht u hu e
    have eq : t%d = u%d := (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
    change t/d = u/d at e
    have z := Nat.mod_add_div t d
    rw [eq,e,Nat.mod_add_div] at z
    exact z.symm
  rw [card_range] at c
  rw [exact_count _ (fun t => t ≡ a [MOD d]), Nat.cast_mul,mul_comm (d:ℝ),mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr pos.ne' : (d:ℝ) ≠ 0),mul_one]
  exact Nat.cast_le.mpr c

theorem truncate {d a : ℕ → ℕ} {F : Finset ℕ} {H : ℕ}
    (nz : ∀ i ∈ F, 1 < d i) (per : ∀ i ∈ F, d i ∣ H) (z y : ℕ) :
    (vacancies d a F z H : ℝ) ≤ (leftOver d a F y H : ℝ) +
      H * ∑ i ∈ rest d F z y, (d i:ℝ)⁻¹ := by
  let skip := fun t => ∀ i ∈ F, d i ≤ z → ¬ t ≡ a i [MOD d i]
  let W := fun i t => flag (t ≡ a i [MOD d i])
  have pt (t) : flag (skip t) ≤ flag (missed d a F y t) + ∑ i ∈ rest d F z y, W i t := by
    have wd (i) (_ : i ∈ rest d F z y) : 0 ≤ W i t := flag_nonneg _
    have zero := sum_nonneg wd
    by_cases h : skip t
    · rw [flag_yes h]
      by_cases g : missed d a F y t
      · rw [flag_yes g]; linarith
      rw [flag_no g,zero_add]
      unfold missed at g
      push Not at g
      obtain ⟨i,hi,sub,w⟩ := g
      have ok : i ∈ rest d F z y := mem_filter.mpr ⟨hi,
        lt_of_not_ge (fun l => h i hi l w),sub⟩
      exact (flag_yes w).symm.le.trans (single_le_sum (f := fun j => W j t) wd ok)
    rw [flag_no h]
    exact add_nonneg (flag_nonneg _) zero
  have r := sum_le_sum (s := range H) (fun t _ => pt t)
  rw [sum_add_distrib,sum_comm (s := range H) (t := rest d F z y)] at r
  have e : (vacancies d a F z H : ℝ) = ∑ t ∈ range H, flag (skip t) := by
    exact (exact_count (range H) skip).symm
  have e' : (leftOver d a F y H : ℝ) = ∑ t ∈ range H, flag (missed d a F y t) := by
    simp [leftOver,flag]
  rw [e,e',mul_sum]
  exact r.trans (add_le_add le_rfl (sum_le_sum fun i hi => spot
    (Nat.zero_lt_of_lt (nz i (mem_filter.mp hi).1)) (per i (mem_filter.mp hi).1) _))

#print axioms truncate
end
end Protected.Moment
