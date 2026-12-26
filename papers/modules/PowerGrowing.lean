import PowerDensity
import Mathlib.Analysis.Real.Pi.Bounds

/-! One exceptional set for the entire sparse range. Both the number of
powers and the input may vary. The size of that range depends on the tolerance. -/
namespace PowerCounts
open AllMultipleQuestion Representation Real
open scoped Classical
noncomputable section
variable {n k j : ℕ} {δ c : ℝ}

lemma sparse_case (large : 16 ≤ n) (jk : j+1 ≤ k)
    (cap : (2*((j:ℝ)+1))*k ≤ δ*Nat.log 2 n) (dp : 0 < δ) (small : δ ≤ 1/2)
    (cp : 0 ≤ c) (cu : c ≤ 1)
    (rare : ¬ frequent (baseBad j c δ) δ (core n)) :
    |density k n - c| ≤ 17*δ := by
  let d := dimension k n
  let H := Nat.log 2 n
  let h := Nat.log 2 (core n)
  have np : 0 < n := by omega
  have H4 : 4 ≤ H := Nat.le_log_of_pow_le (by decide) large
  have le : H ≤ h+2 := (lengths np).2.2
  have jd : j ≤ d := by unfold d dimension;split <;> omega
  have dk : d ≤ k := by unfold d dimension;split <;> omega
  have half : (H:ℝ) ≤ 2*(h:ℝ) := by exact_mod_cast (show H ≤ 2*h by omega)
  have sc : ((j:ℝ)+1)*d ≤ δ*h := by
    have x := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr dk)
      (show (0:ℝ) ≤ (j:ℝ)+1 by positivity)
    change 2*((j:ℝ)+1)*k ≤ δ*H at cap
    linarith only [x,cap,mul_le_mul_of_nonneg_left half dp.le]
  have capd : (d:ℝ) ≤ δ*h := by
    linarith only [sc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) d)]
  have dh : d ≤ h := by
    have le1 : δ ≤ 1 := by linarith
    exact_mod_cast capd.trans (mul_le_of_le_one_left (by positivity) le1)
  have top : (d:ℝ) ≤ δ*H := capd.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (lengths np).2.1) dp.le)
  let r := d-j
  have eq : r+j = d := by unfold r;omega
  have few : load (baseBad j c δ) h r (core n) ≤ δ*volume h r :=
    le_of_not_gt fun e => rare ⟨r,by change r ≤ h;omega,e⟩
  have est : |fraction (r+j) (core n) - c| ≤ 14*δ :=
    prefix_bound (cases_core np).1 rfl (show 2 ≤ h by omega)
      (by rw [← Nat.cast_add,eq];exact sc) (by change r+j ≤ h;omega) dp small cp cu few
  rw [eq] at est
  have sca := density_scale (by omega : 0 < k) np (by change 2 ≤ H;omega) dh top
  exact (abs_sub_le (density k n) (fraction d (core n)) c).trans
    ((add_le_add sca est).trans_eq (by ring))

lemma constant_unit : 0 ≤ (8:ℝ)/π^2 ∧ (8:ℝ)/π^2 ≤ 1 := by
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  nlinarith [Real.pi_gt_three]

def simultaneous : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 < K ∧ ∃ ρ : ℝ, 0 < ρ ∧
    negligible (fun n => ∃ k ≥ K, (k:ℝ) ≤ ρ*Nat.log 2 n ∧ η < |density k n - 8/π^2|)

theorem growing : simultaneous := by
  intro η ep
  let δ := min (η/17) (1/2)
  have dp : 0 < δ := by unfold δ;positivity
  have small : δ ≤ 1/2 := min_le_right ..
  have tol : 17*δ ≤ η := by linarith only [show δ ≤ η/17 from min_le_left ..]
  obtain ⟨j,jp,hj⟩ := Representation.constant δ dp
  have old : negligible (baseBad j (8/π^2) δ) := (hj j le_rfl).2
  have bound := sparse old dp
  refine ⟨j+1,by omega,δ/(2*((j:ℝ)+1)),by positivity,pullback (N:=16) bound bound ?_⟩
  intro n _ large bad
  obtain ⟨k,jk,cap,bad⟩ := bad
  have force : frequent (baseBad j (8/π^2) δ) δ (core n) := by
    by_contra rare
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (k:ℝ)] at cap
    exact bad.not_ge ((sparse_case large jk cap dp small constant_unit.1 constant_unit.2 rare).trans tol)
  by_cases d : 4 ∣ n
  · exact Or.inr ⟨d,force⟩
  exact Or.inl ⟨d,force⟩

#print axioms growing
end
end PowerCounts
