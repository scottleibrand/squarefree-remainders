import TripleBridge
import Mathlib.MeasureTheory.Integral.Pi
namespace TripleCount
open Finset Real MeasureTheory
noncomputable section

def cone (r : ℕ) := Set.univ.pi (fun _ : Fin r => Set.Ici (0:ℝ))
variable {v a D : ℝ} {r : ℕ}

theorem normalize (hv : 0 < v) (n : ℕ) :
    (∫ x in cone n, iidWeight v x) = 1 := by
  have one : (∫ x in Set.Ici (0:ℝ), v * exp (-(v*x))) = 1 := by
    simp_rw [←neg_mul]
    rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hv)]
    simp [hv.ne']
  rw [cone,volume_pi,Measure.restrict_pi_pi]
  unfold iidWeight
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (x : ℝ) => v*exp (-(v*x)))]
  simp [one]

theorem iidInt (hv : 0 < v) {A : Set (Times r)} (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i) :
    IntegrableOn (iidWeight v) A := by
  have q : IntegrableOn (iidWeight v) (cone r) := by
    by_contra e
    exact one_ne_zero ((normalize hv r).symm.trans (integral_undef e))
  exact q.mono_set fun x hx i _ => pos x hx i

def lossRate (v a : ℝ) := v*a - 1 - log (v*a)
def slack (v a : ℝ) := |a⁻¹-v|
def extreme (v a D : ℝ) (x : Times r) :=
  (a⁻¹-v)*(totalGap x-a*r) ≤ -slack v a*D

theorem decayRate (hv : 0 < v) (ha : 0 < a) (ne : v*a ≠ 1) :
    0 < lossRate v a ∧ 0 < slack v a := by
  have p := log_lt_sub_one_of_pos (mul_pos hv ha) ne
  refine ⟨sub_pos.mpr p,abs_pos.mpr (sub_ne_zero.mpr ?_)⟩
  intro e
  exact ne (by rw [←e,inv_mul_cancel₀ ha.ne'])

lemma tiltIid (hv : 0 < v) (ha : 0 < a) (x : Times r) :
    iidWeight v x = exp ((a⁻¹-v)*(totalGap x-a*r) - lossRate v a*r) * iidWeight a⁻¹ x := by
  rw [iidEq,iidEq,lossRate,show (a⁻¹-v)*(totalGap x-a*r) - (v*a-1-log (v*a))*r =
    r*log (v*a) + (a⁻¹-v)*totalGap x by field_simp;ring,
    exp_add,exp_nat_mul,exp_log (mul_pos hv ha),mul_pow]
  rw [show -(v*totalGap x) = (a⁻¹-v)*totalGap x + -(a⁻¹*totalGap x) by ring,
    exp_add,inv_pow]
  have p := pow_pos ha r
  field_simp

theorem deviation (hv : 0 < v) (ha : 0 < a)
    {A : Set (Times r)} (ma : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i)
    (bad : ∀ x ∈ A, extreme v a D x) :
    (∫ x in A, iidWeight v x) ≤ exp (-slack v a*D - lossRate v a*r) := by
  have c := exp_pos (-slack v a*D - lossRate v a*r)
  have h (x : Times r) : 0 ≤ iidWeight a⁻¹ x :=
    prod_nonneg fun _ _ => mul_nonneg (by positivity) (exp_pos _).le
  have m : ∫ x in A, iidWeight a⁻¹ x ≤ 1 :=
    (setIntegral_mono_set (iidInt (inv_pos.mpr ha)
      (A:=cone r) (fun x hx i => hx i (Set.mem_univ i))) (ae_of_all _ h)
      (ae_of_all _ fun x hx i _ => pos x hx i)).trans_eq (normalize (inv_pos.mpr ha) r)
  refine le_trans ?_ (mul_le_of_le_one_right c.le m)
  rw [←integral_const_mul]
  apply setIntegral_mono_on (iidInt hv pos) ((iidInt (inv_pos.mpr ha) pos).const_mul _) ma
  intro x hx
  rw [tiltIid hv ha]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_sub (bad x hx) le_rfl)) (h x)
end
end TripleCount
#print axioms TripleCount.normalize
#print axioms TripleCount.decayRate
#print axioms TripleCount.deviation
