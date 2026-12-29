import MarkCompare
import PrimeFirst

/-! All mixed prime moments of the unweighted squared-divisor law,
with explicit recursive constants and no probability hypothesis. -/
open Filter Topology Finset
noncomputable section
namespace PrimeLogs

def rate (c : List ℕ → ℝ) (k : ℕ) (R : List ℕ) : ℝ := c R * beta k (3+R.sum)

/-- Split off the block containing the first position. The depth bound is
the maximum number of remaining blocks and may start at the list length. -/
def mixed : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | _+1, [] => 1
  | depth+1, j::J => 4 * splits (rate (mixed depth)) (j-1) J []

def constant (J : List ℕ) : ℝ := mixed J.length J

theorem expand_mean {depth : ℕ} {c : List ℕ → ℝ}
    (h : ∀ R : List ℕ, R.length ≤ depth → Positive R →
      Mean (F R) (3+R.sum) (c R/Real.pi^2))
    (k : ℕ) {J R : List ℕ} (hJ : Positive J) (hR : Positive R)
    (hle : J.length + R.length ≤ depth) :
    Mean (expand k J R) (4+(k+J.sum+R.sum)) (splits (rate c) k J R / Real.pi^2) := by
  induction J generalizing R k with
  | nil =>
    simp only [List.length_nil,zero_add] at hle
    have t := (h R hle hR).higher (F_nn R) (by omega) k
    rw [List.sum_nil,show 4+(k+0+R.sum) = 3+R.sum+k+1 by omega,
      expand_nil,splits,rate,← div_mul_eq_mul_div]
    exact t
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    rw [List.length_cons] at hle
    have t := ih (k+j) hJ hR (by omega)
    have u := ih k hJ (positive_cons.mpr ⟨hj,hR⟩)
      (by rw [List.length_cons]; omega)
    rw [List.sum_cons,show k+J.sum+(j+R.sum) = k+j+J.sum+R.sum by omega] at u
    rw [expand_cons, List.sum_cons,show k+(j+J.sum) = k+j+J.sum by omega,splits,add_div]
    exact t.add u

lemma F_empty : F [] = T := by ext n; simp [F_apply]

theorem mixed_mean (depth : ℕ) (J : List ℕ) (hle : J.length ≤ depth) (hJ : Positive J) :
    Mean (F J) (3+J.sum) (mixed depth J / Real.pi^2) := by
  induction depth generalizing J with
  | zero =>
    have h : J = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h,F_empty,mixed]
    exact T_mean
  | succ depth ih =>
    cases J with
    | nil =>
      rw [F_empty,mixed]
      exact T_mean
    | cons j J =>
      obtain ⟨hj,hJs⟩ := positive_cons.mp hJ
      obtain _|k := j
      · omega
      have t := expand_mean ih k hJs (R:=[]) (by simp [Positive])
        (by simpa only [List.length_cons,Nat.succ_le_succ_iff,List.length_nil,Nat.add_zero]
          using hle)
      rw [List.sum_nil,Nat.add_zero] at t
      rw [mixed, Nat.succ_sub_one,mul_div_assoc]
      exact recover_mark hJs t

theorem constant_mean (J : List ℕ) (hJ : Positive J) :
    Mean (F J) (3+J.sum) (constant J / Real.pi^2) :=
  mixed_mean J.length J le_rfl hJ

end PrimeLogs

namespace DeltaLimit
open PrimeLogs

theorem primeMoment_value (J : List ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * (J.map (primeMoment n x)).prod) / total (fun _ => 1) x)
      atTop (𝓝 (constant J)) := by
  have t := primeMoment_from_mean J (constant_mean J hJ)
  rwa [show constant J / Real.pi^2 / (1 / Real.pi^2) = constant J by field_simp] at t

theorem primeMoment_limit (J : List ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) :
    ∃ c : ℝ, Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * (J.map (primeMoment n x)).prod) / total (fun _ => 1) x)
      atTop (𝓝 c) := ⟨_,primeMoment_value J hJ⟩

#print axioms PrimeLogs.constant_mean
#print axioms primeMoment_value
#print axioms primeMoment_limit
#print axioms primeMoment_one

end DeltaLimit
