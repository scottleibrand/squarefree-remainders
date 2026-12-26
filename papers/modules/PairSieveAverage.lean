import PairSieveFactors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Choose

/-! Average the completion factor by the factorization
h=w f d² e³. The mild loss of three harmonic sums avoids a
Dirichlet-series argument. -/
namespace PairSieve
open Finset Real
open scoped Classical
noncomputable section

def mass (H : ℕ) : ℝ := ∑ i ∈ Icc 1 H, 1/(i:ℝ)

theorem mass_bound (H : ℕ) : mass H ≤ 1+log H := by
  have h := harmonic_le_one_add_log H
  simpa only [mass,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using h

theorem mass_nn (H : ℕ) : 0 ≤ mass H := by unfold mass; positivity

private abbrev Code := ℕ × ℕ × ℕ × ℕ

private def records (H : ℕ) (t : ℤ) : Finset Code :=
  (6*t.natAbs).divisors ×ˢ (Icc 1 H ×ˢ (Icc 1 H ×ˢ Icc 1 H))

private def charge (H : ℕ) (r : Code) : ℝ :=
  √(H:ℝ) * (1/(r.2.1:ℝ)) * (1/(r.2.2.1:ℝ)) * (1/(r.2.2.2:ℝ))

private theorem charge_sum (H : ℕ) (t : ℤ) :
    (∑ r ∈ records H t, charge H r) = √(H:ℝ)*(6*t.natAbs).divisors.card*(mass H)^3 := by
  simp only [records,charge,mass,sum_product,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul]
  ring

private theorem range_factors {H h w f d e : ℕ} (i : h ∈ Icc 1 H)
    (eq : h=w*f*d^2*e^3) :
    w ∈ Icc 1 H ∧ d ∈ Icc 1 H ∧ e ∈ Icc 1 H ∧ 0 < f := by
  obtain ⟨hp,hx⟩ := mem_Icc.mp i
  have wb : w ∣ h := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have db : d ∣ h := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have eb : e ∣ h := eq ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have fb : f ∣ h := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos wb hp,(Nat.le_of_dvd hp wb).trans hx⟩,
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos db hp,(Nat.le_of_dvd hp db).trans hx⟩,
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos eb hp,(Nat.le_of_dvd hp eb).trans hx⟩,
    Nat.pos_of_dvd_of_pos fb hp⟩

private theorem payment {H h w f d e : ℕ} (i : h ∈ Icc 1 H) (eq : h=w*f*d^2*e^3) :
    1/√(w:ℝ) ≤ charge H (f,w,d,e) := by
  obtain ⟨wi,di,ei,fp⟩ := range_factors i eq
  have wp : 0 < w := (mem_Icc.mp wi).1
  have dp : 0 < d := (mem_Icc.mp di).1
  have ep : 0 < e := (mem_Icc.mp ei).1
  have bound : w*d^2*e^2 ≤ H := by
    apply le_trans _ (mem_Icc.mp i).2
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right w fp))
      (Nat.pow_le_pow_right ep (by decide))
  have l : (w:ℝ)*d^2*e^2 ≤ H := by exact_mod_cast bound
  have r : (w:ℝ)*d*e ≤ √(H:ℝ)*√(w:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (√(H:ℝ)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    exact (le_of_eq (by ring : ((w:ℝ)*d*e)^2 = (w*d^2*(e:ℝ)^2)*w)).trans
      (mul_le_mul_of_nonneg_right l (by positivity))
  simp only [charge]
  field_simp
  linarith only [r]

theorem average (H : ℕ) {t : ℤ} (tn : t ≠ 0) :
    ∃ W : ℕ → Finset ℕ, (∀ h ∈ Icc 1 H, Good h (W h) t) ∧
      ∑ h ∈ Icc 1 H, 1/√(core (W h):ℝ) ≤
        √(H:ℝ)*(6*t.natAbs).divisors.card*(mass H)^3 := by
  choose! W f d e facts using fun h (i : h ∈ Icc 1 H) =>
    factors t (show 0 < h from (mem_Icc.mp i).1)
  refine ⟨W,fun h i => (facts h i).1,?_⟩
  rw [← charge_sum]
  apply sum_le_sum_of_injOn (fun h => (f h,core (W h),d h,e h))
  · intro i hi j hj eq
    have p := congrArg (fun x : Code => x.2.1*x.1*x.2.2.1^2*x.2.2.2^3) eq
    exact (facts i hi).2.2.trans (p.trans (facts j hj).2.2.symm)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨_,dv,eq⟩ := facts i hi
    obtain ⟨wi,di,ei,_⟩ := range_factors hi eq
    have tp := Int.natAbs_pos.mpr tn
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by positivity⟩,
      mem_product.mpr ⟨wi,mem_product.mpr ⟨di,ei⟩⟩⟩
  · exact fun _ h => payment h (facts _ h).2.2
  · intros
    unfold charge
    positivity

end
end PairSieve
