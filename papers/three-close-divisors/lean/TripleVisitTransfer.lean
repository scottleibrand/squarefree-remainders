import TripleOccupation
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

variable {n : ℕ} {v a b M H : ℝ} {d : ℕ → ℝ}

def multiplier (v : ℝ) (d : ℕ → ℝ) (r : ℕ) :=
  exp (-(meanSum d r) - tiltCost v (meanSum d r) d r)

lemma chargeEq (hv : 0 < v) (hd : ∀ i < n, 0 < d i) (last : (d n)⁻¹ = v)
    (x : Times n) :
    charged d x = multiplier v d n * exp (-(v*walk d x n)) := by
  have a := clockRatio hv (meanSum d n) n d (gaps x) (walk d x) hd last (by simp [walk])
    (fun i _ => by rw [walk,walk,Finset.sum_range_succ];ring)
  rw [show (∑ i ∈ Finset.range n, gaps x i) = totalGap x from fullTime x,←sumWalk d x,
    exp_add,exp_add] at a
  unfold charged multiplier
  rw [exp_sub,a,exp_neg]
  field_simp

def Smooth (d : ℕ → ℝ) (n : ℕ) (rate M : ℝ) : Prop :=
  let f := (rows d mark n).1
  let g := (rows d mark n).2
  IntegrableOn (tilt rate f) (Ici (0:ℝ)) ∧ IntegrableOn (tilt rate g) (Ici (0:ℝ)) ∧
  (∫ x in Ici (0:ℝ), tilt rate g x) ≤ M*(∫ x in Ici (0:ℝ), tilt rate f x)

/-- The same moment needed by the lower schedule, now over the actual
product of gap densities. The smooth input has no hard endpoint test. -/
theorem chargedVisits (hv : 0 < v) (pa : 0 < a) (pb : 0 < b) (pm : 0 ≤ M)
    (steps : ∀ i ≤ n, 1 ≤ a*d i) (last : (d (n+1))⁻¹ = v)
    (ph : 1 ≤ H) (smooth : Smooth d n (a+2*b) M) :
    let A := paths d (n+1) (Icc H (2*H))
    (∫ x in A, charged d x * visits d x) ≤ M*inflation a b * weightIntegral d A := by
  intro A
  have pos (i) (hi : i ≤ n) : 0 < d i := by
    by_contra! h;linarith [mul_nonpos_of_nonneg_of_nonpos pa.le h,steps i hi]
  have warm : Continuous mark := by unfold mark;fun_prop
  have dec : AntitoneOn mark (Ici 0) := fun _ _ _ _ h => exp_le_exp.mpr (neg_le_neg h)
  obtain ⟨fi,gi,low⟩ := smooth
  have est := compactVisits pa pb pm warm (fun _ _ => (exp_pos _).le) dec steps v H ph fi gi low
  have target : Icc H (2*H) ⊆ Ici 0 := fun _ h => le_trans (by linarith : 0 ≤ H) h.1
  obtain ⟨one,two⟩ := rowIntegrals pos v measurableSet_Icc target Icc_subset_Iic_self
  have ce := chargeEq hv (n:=n+1) (fun i hi => pos i (Nat.le_of_lt_succ hi)) last
  have raw : (∫ x in A, charged d x * visits d x) =
      multiplier v d (n+1) * (∫ t in Icc H (2*H), tilt v (rows d mark n).2 t) := by
    rw [←two,←integral_const_mul]
    refine setIntegral_congr_fun (pathsMeas measurableSet_Icc) fun x _ => ?_
    rw [ce,mul_assoc]
  rw [raw,weightIntegral]
  simp_rw [ce]
  rw [integral_const_mul]
  unfold A
  rw [one,mul_left_comm (M*inflation a b)]
  exact mul_le_mul_of_nonneg_left est (exp_pos _).le
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.chargedVisits
