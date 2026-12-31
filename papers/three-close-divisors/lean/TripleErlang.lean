import TripleWeighted
import StefAtoms
namespace TripleCount
open Real MeasureTheory StefWalk
noncomputable section

/-- Density on the positive half-line for k+1 gaps, each at rate v. -/
def erlang (v : ℝ) (k : ℕ) (x : ℝ) := v * StefWalk.mass (v*x) k

lemma atMode {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    StefWalk.mass z k = exp (k-z + k*log (z/k)) * StefWalk.mass k k := by
  have hp : (0:ℝ) < k := by positivity
  rw [exp_add,exp_nat_mul,exp_log (by positivity),exp_sub]
  unfold StefWalk.mass
  rw [exp_neg,exp_neg,div_pow]
  field_simp

theorem localGamma {k : ℕ} (hk : 0 < k) {D z : ℝ} (lo : (k:ℝ)/2 ≤ z)
    (near : (z-k)^2 ≤ D^2*k) :
    exp (-2-2*D^2) ≤ StefWalk.mass z k * √(k:ℝ) := by
  have p : (0:ℝ) < k := by positivity
  have q : 0 < z := lt_of_lt_of_le (by positivity) lo
  have logb := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at logb
  have aux : -(2*D^2) ≤ k-z + k*log (z/k) := by
    rw [log_div q.ne' p.ne']
    have b := mul_le_mul_of_nonneg_right logb q.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ q.ne'] at b
    apply le_of_mul_le_mul_right _ q
    nlinarith only [near,mul_le_mul_of_nonneg_left b p.le,
      mul_le_mul_of_nonneg_left lo (sq_nonneg D)]
  rw [atMode hk q,mul_assoc,sub_eq_add_neg,exp_add,mul_comm (exp (-2))]
  exact mul_le_mul (exp_le_exp.mpr aux) (atom_lower hk le_rfl (by linarith))
    (exp_pos _).le (exp_pos _).le

theorem gammaUpper {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    StefWalk.mass z k * √(k:ℝ) ≤ 1 := by
  rcases hz.eq_or_lt with h|h
  · subst z;simp [StefWalk.mass,zero_pow hk.ne']
  have hp : (0:ℝ) < k := by positivity
  have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hp)) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at q
  rw [atMode hk h,mul_assoc]
  refine (mul_le_of_le_one_left ?_ (exp_le_one_iff.mpr (by linarith))).trans
    (atom_upper hp.le k)
  unfold StefWalk.mass;positivity

theorem convGamma (v x : ℝ) (k : ℕ) :
    (∫ y in (0:ℝ)..x, erlang v k y * erlang v 0 (x-y)) = erlang v (k+1) x := by
  let c := v^2 * exp (-(v*x)) * v^k / (k.factorial:ℝ)
  have f (y : ℝ) : erlang v k y * erlang v 0 (x-y) = c*y^k := by
    unfold erlang StefWalk.mass c
    rw [show -(v*x) = -(v*y) + -(v*(x-y)) by ring,exp_add,mul_pow]
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    ring
  simp_rw [f]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  unfold c erlang StefWalk.mass
  rw [zero_pow (by omega : k+1 ≠ 0),sub_zero,Nat.factorial_succ]
  push_cast
  rw [mul_pow,pow_succ v]
  have p : 0 < (k:ℝ)+1 := by positivity
  field_simp
  ring
end
end TripleCount
#print axioms TripleCount.localGamma
#print axioms TripleCount.gammaUpper
#print axioms TripleCount.convGamma

namespace TripleCount
open Real MeasureTheory
noncomputable section

theorem unitBand {k : ℕ} (hk : 0 < k) {v t D : ℝ} (hv : 0 < v)
    (lo : (k:ℝ)/2 ≤ v*(t-1))
    (near : ∀ x ∈ Set.Icc (t-1) t, (v*x-k)^2 ≤ D^2*k) :
    let P := ∫ x in (t-1)..t, erlang v k x
    v*exp (-2-2*D^2) ≤ P*√(k:ℝ) ∧ P*√(k:ℝ) ≤ v := by
  have a : t-1 ≤ t := by linarith
  have c : Continuous (fun x => erlang v k x * √(k:ℝ)) := by
    unfold erlang StefWalk.mass
    fun_prop
  have bounds (x : ℝ) (hx : x ∈ Set.Icc (t-1) t) :
      v*exp (-2-2*D^2) ≤ erlang v k x * √(k:ℝ) ∧ erlang v k x * √(k:ℝ) ≤ v := by
    have q := lo.trans (mul_le_mul_of_nonneg_left hx.1 hv.le)
    rw [erlang,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (localGamma hk q (near x hx)) hv.le,
      mul_le_of_le_one_right hv.le (gammaUpper hk ((by positivity : (0:ℝ) ≤ k/2).trans q))⟩
  have low := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) a intervalIntegrable_const
    (c.intervalIntegrable _ _) (fun x hx => (bounds x hx).1)
  have high := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) a (c.intervalIntegrable _ _)
    intervalIntegrable_const (fun x hx => (bounds x hx).2)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_mul_const] at low high
  simpa [sub_sub_cancel] using And.intro low high
end
end TripleCount
#print axioms TripleCount.unitBand
