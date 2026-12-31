import TripleVisitTransfer
namespace TripleCount.Occupation
open Real Set MeasureTheory Finset
noncomputable section

def scale (d : ℕ → ℝ) (r : ℕ) := ∏ i ∈ range r, (d i)⁻¹ * exp (-1)

def densityAt (d : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  scale d (n+1) * tilt (d (n+1))⁻¹ (rows d mark n).1 y
def fee (d : ℕ → ℝ) (i : ℕ) := (d (i+1))⁻¹ - (d i)⁻¹

variable {v : ℝ} {n : ℕ} {d : ℕ → ℝ}

theorem multiplierEq (hv : 0 < v) (hd : ∀ i < n, 0 < d i) (last : (d n)⁻¹ = v) :
    multiplier v d n = scale d n := by
  let x : Times n := fun i => d i.val
  have val (i) (hi : i < n) : gaps x i = d i := by simp [gaps,hi,x]
  have flat (i) (hi : i ≤ n) : walk d x i = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [val _ ((mem_range.mp hj).trans_le hi),sub_self]
  have zero : charge d (walk d x) n = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [flat _ (mem_range.mp hj),mul_zero]
  have a := chargeEq hv hd last x
  rw [charged,zero,flat n le_rfl,mul_zero,neg_zero,exp_zero,mul_one,mul_one] at a
  rw [←a]
  refine prod_congr rfl fun i hi => ?_
  rw [val i (mem_range.mp hi),div_self (hd i (mem_range.mp hi)).ne']

lemma visitMark : AntitoneOn mark (Set.Ici 0) := fun _ _ _ _ h => exp_le_exp.mpr (neg_le_neg h)

theorem densityMass (hd : ∀ i ≤ n+1, 0 < d i) {H : ℝ} (ph : 0 ≤ H) :
    weightIntegral d (paths d (n+1) (Set.Icc H (2*H))) =
      ∫ y in Set.Icc H (2*H), densityAt d n y := by
  have hv := inv_pos.mpr (hd (n+1) le_rfl)
  have hp (i) (hi : i < n+1) := hd i hi.le
  have sub : Set.Icc H (2*H) ⊆ Set.Ici 0 := fun _ h => le_trans ph h.1
  have one := (rowIntegrals (n:=n) (fun i hi => hp i (Nat.lt_succ_of_le hi)) (d (n+1))⁻¹
    measurableSet_Icc sub Set.Icc_subset_Iic_self).1
  unfold weightIntegral densityAt
  simp_rw [chargeEq hv hp rfl]
  rw [integral_const_mul,one,multiplierEq hv hp rfl,integral_const_mul]

lemma densityStart (pd : 0 < d 0) (y : ℝ) : densityAt d 0 y =
    (d 0)⁻¹ * exp (-((d 0)⁻¹*(y+d 0))) * exp (-(fee d 0)*y) := by
  simp only [densityAt,scale,tilt,rows,Nat.zero_add,Finset.range_one,Finset.prod_singleton,one_mul]
  rw [mul_assoc,mul_assoc (d 0)⁻¹,←exp_add,←exp_add]
  unfold fee
  congr 2
  linarith only [inv_mul_cancel₀ pd.ne']

theorem densityAdvance (pd : 0 < d (n+1)) (y : ℝ) :
    let s := d (n+1)
    densityAt d (n+1) y =
      (∫ x in Set.Icc 0 (y+s), densityAt d n x * (s⁻¹*exp (-(s⁻¹*(y-x+s))))) *
        exp (-(fee d (n+1))*y) := by
  intro s
  have e : densityAt d (n+1) y = ∫ x in Set.Icc 0 (y+s),
      scale d (n+1+1) * ((rows d mark n).1 x * exp (-((d (n+1+1))⁻¹*y))) := by
    rw [integral_const_mul,integral_mul_const];rfl
  rw [e,←integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have k : scale d (n+1+1) = scale d (n+1)*(s⁻¹*exp (-1)) := Finset.prod_range_succ _ _
  have id : exp (-1) * exp (-((d (n+1+1))⁻¹*y)) =
      exp (-(s⁻¹*x)) * exp (-(s⁻¹*(y-x+s))) * exp (-(fee d (n+1))*y) := by
    rw [←exp_add,←exp_add,←exp_add]
    congr 1
    unfold fee s
    linarith only [inv_mul_cancel₀ pd.ne']
  rw [k,densityAt,tilt]
  change _ = scale d (n+1) * ((rows d mark n).1 x * exp (-(s⁻¹*x))) *
    (s⁻¹*exp (-(s⁻¹*(y-x+s)))) * exp (-(fee d (n+1))*y)
  linear_combination (scale d (n+1)*s⁻¹*(rows d mark n).1 x)*id
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.densityMass
#print axioms TripleCount.Occupation.densityAdvance
