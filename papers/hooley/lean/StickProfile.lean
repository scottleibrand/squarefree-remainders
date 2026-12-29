import StickLaw

/-! The actual broken pieces and their power sums on an infinite path.
The pointwise estimates also cover exceptional paths with leftover mass. -/
open Finset Filter Topology MeasureTheory
open scoped unitInterval
noncomputable section
namespace StickFour
open PrimeLogs

def remaining (ω : Path) (n : ℕ) : ℝ := ∏ i ∈ range n, (1-(ω i:ℝ))
def piece (ω : Path) (n : ℕ) : ℝ := remaining ω n * (ω n:ℝ)
def power (ω : Path) (j : ℕ) : ℝ := ∑' i, piece ω i ^ j

@[fun_prop] lemma piece_cont (n : ℕ) : Continuous (fun ω => piece ω n) := by
  unfold piece remaining
  fun_prop

@[fun_prop] lemma power_meas (j : ℕ) : Measurable (fun ω => power ω j) :=
  Measurable.tsum (fun i => (piece_cont i).measurable.pow_const j)

lemma remaining_unit (ω : Path) (n : ℕ) : remaining ω n ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i ∈ range n, 0 ≤ 1-(ω i:ℝ) := fun i _ => sub_nonneg.mpr (ω i).2.2
  exact ⟨prod_nonneg h, prod_le_one₀ h (fun i _ => sub_le_self _ (ω i).2.1)⟩

lemma in_unit_mul {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    u*v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩

lemma piece_unit (ω : Path) (n : ℕ) : piece ω n ∈ Set.Icc (0:ℝ) 1 :=
  in_unit_mul (remaining_unit ω n) (ω n).2

lemma piece_sum (ω : Path) (n : ℕ) : ∑ i ∈ range n, piece ω i = 1 - remaining ω n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [sum_range_succ,ih,piece,remaining,remaining,prod_range_succ]
    ring

lemma piece_cap (ω : Path) (n : ℕ) : ∑ i ∈ range n, piece ω i ≤ 1 := by
  rw [piece_sum]
  exact sub_le_self _ (remaining_unit ω n).1

lemma piece_summable (ω : Path) : Summable (piece ω) :=
  summable_of_sum_range_le (fun n => (piece_unit ω n).1) (piece_cap ω)

lemma piece_power {j : ℕ} (hj : 1 ≤ j) (ω : Path) :
    Summable (fun i => piece ω i ^ j) :=
  (piece_summable ω).of_nonneg_of_le (fun i => pow_nonneg (piece_unit ω i).1 _)
    (fun i => pow_le_of_le_one (piece_unit ω i).1 (piece_unit ω i).2 (by omega))

lemma power_unit {j : ℕ} (hj : 1 ≤ j) (ω : Path) : power ω j ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg (fun i => pow_nonneg (piece_unit ω i).1 _),?_⟩
  apply le_of_tendsto ((piece_power hj ω).tendsto_sum_tsum_nat)
  filter_upwards with n
  exact (sum_le_sum fun i _ => pow_le_of_le_one (piece_unit ω i).1 (piece_unit ω i).2
    (by omega : j ≠ 0)).trans (piece_cap ω n)

@[simp] lemma piece_zero (ω : Path) : piece ω 0 = (ω 0:ℝ) := by simp [piece,remaining]

lemma piece_succ (ω : Path) (i : ℕ) : piece ω (i+1) = (1-(ω 0:ℝ)) * piece (rest ω) i := by
  simp only [piece,remaining,rest,prod_range_succ']
  ring

theorem power_split (ω : Path) {j : ℕ} (hj : 1 ≤ j) :
    power ω j = (ω 0:ℝ)^j + (1-(ω 0:ℝ))^j * power (rest ω) j := by
  unfold power
  rw [(piece_power hj ω).tsum_eq_zero_add,piece_zero]
  simp only [piece_succ,mul_pow,tsum_mul_left]

lemma mark_meas (J : List ℕ) : Measurable (fun ω => mark (power ω) J) := by
  induction J with
  | nil => simp
  | cons j J ih => exact (power_meas j).mul ih

lemma mark_unit {J : List ℕ} (hJ : Positive J) (ω : Path) :
    mark (power ω) J ∈ Set.Icc (0:ℝ) 1 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    exact in_unit_mul (power_unit hj ω) (ih hJ)

lemma unit_integrable {g : Path → ℝ} (hg : Measurable g)
    (h : ∀ ω, g ω ∈ Set.Icc (0:ℝ) 1) : Integrable g sticks := by
  apply Integrable.of_bound hg.aestronglyMeasurable 1
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (h ω).1]
  exact (h ω).2

#print axioms power_unit
#print axioms power_split
#print axioms mark_unit

end StickFour
