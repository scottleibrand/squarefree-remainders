import SplitAffordable

namespace Protected.Moment
open Finset Real Filter
open scoped Classical
noncomputable section
variable {n y H z : ℕ} {B : ℕ → ℝ} {m d a : ℕ → ℕ} {F G : Finset ℕ}

lemma grouped_price (cap : supply d m F) (f : ℕ → ℝ) (nn : ∀ j, 0 ≤ f j) :
    (∑ i ∈ F, f (d i)) ≤ ∑ j ∈ F.image d, (m j:ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to (g := d) (t := F.image d) (fun _ hi => mem_image_of_mem _ hi)]
  refine sum_le_sum fun j _ => ?_
  have eq : (∑ i ∈ F.filter (fun i => d i = j), f (d i)) =
      ∑ _ ∈ F.filter (fun i => d i = j), f j :=
    sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
  rw [eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap j)) (nn j)

def logToll (B : ℕ → ℝ) (m : ℕ → ℕ) (j : ℕ) :=
  (1+(log (m j))^2) * val B j

def LogBudget (m : ℕ → ℕ) :=
  ∃ (B : ℕ → ℝ) (C : ℝ), Stable B (1/8) ∧ 0 ≤ C ∧
    ∀ S : Finset ℕ, (∀ j ∈ S, 1 < j) →
      ∑ j ∈ S, (m j:ℝ) * logToll B m j ≤ C

lemma log_full (lo : ∀ p, 1 ≤ B p) (d m : ℕ → ℕ) (F : Finset ℕ) :
    weightedMass B d F ≤ ∑ i ∈ F, logToll B m (d i) :=
  sum_le_sum fun _ _ => le_mul_of_one_le_left (val_nn lo _) (le_add_of_nonneg_right (sq_nonneg _))

lemma log_tail (lo : ∀ p, 1 ≤ B p) (hy : 2 ≤ y) (d m : ℕ → ℕ) (F : Finset ℕ) :
    weightedMass B d (F \ lightRows d m F y) ≤
      (16 * ∑ i ∈ F, logToll B m (d i))/(log y)^2 := by
  have py := log_pos (Nat.one_lt_cast.mpr hy : (1:ℝ) < y)
  rw [le_div_iff₀ (by positivity),weightedMass,sum_mul,mul_sum]
  have nn (i) : 0 ≤ logToll B m (d i) :=
    mul_nonneg (by positivity) (val_nn lo _)
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ =>
    mul_nonneg (by norm_num) (nn i))
  intro i hi
  obtain ⟨h,g⟩ := mem_sdiff.mp hi
  have q : powAt (1/4) y < m (d i) := lt_of_not_ge fun e => g (mem_filter.mpr ⟨h,e⟩)
  have v := log_lt_log (powpos ..) q
  rw [powAt,log_exp] at v
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/4*log y) v.le 2
  have w : (log y)^2 ≤ 16*(1+(log (m (d i)))^2) := by linarith
  rw [logToll,←mul_assoc,mul_comm (val B (d i))]
  exact mul_le_mul_of_nonneg_right w (val_nn lo _)

#print axioms log_tail
end
end Protected.Moment
