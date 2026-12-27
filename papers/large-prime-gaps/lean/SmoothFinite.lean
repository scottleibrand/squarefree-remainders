import SmoothEuler

namespace Protected.Moment
open Finset Real Filter
open scoped Classical
noncomputable section
variable {d a : ℕ → ℕ} {F : Finset ℕ} {n y H z : ℕ}

def Rare (d : ℕ → ℕ) (F : Finset ℕ) (y z : ℕ) (M : ℝ) :=
  0 ≤ M ∧ ∀ r, (((rest d F z y).filter (fun i => d i = r)).card:ℝ) ≤ M

lemma unique (F : Finset ℕ) (y z : ℕ) : Rare id F y z 1 := by
  refine ⟨zero_le_one,fun r => Nat.cast_le_one.mpr (card_le_one.mpr ?_)⟩
  exact fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

def quota (s : ℝ) (y z : ℕ) := exp (4 * exp (s * log y) * (4 + 8*log (2*log y)) - s*log z)

lemma rankin {M s : ℝ} (sp : 0 ≤ s) (h : s ≤ 1/2) (hy : 2 ≤ y) (zp : 0 < z)
    (rar : Rare d F y z M) :
    (∑ i ∈ rest d F z y, (d i:ℝ)⁻¹) ≤ M * quota s y z := by
  let S := rest d F z y
  let G := S.image d
  have mem (r) (hr : r ∈ G) : z < r ∧ r.primeFactors ⊆ past y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp hi).2
  have t := smooth_sum sp h hy (F := G)
    (fun r hr => ⟨zp.trans (mem r hr).1,(mem r hr).2⟩)
  have u (r : ℕ) (hr : r ∈ G) :
      (r:ℝ)⁻¹ ≤ ratio s r / exp (s*log z) := by
    have rr := (mem r hr).1
    have pp := Nat.cast_pos (α:=ℝ) |>.mpr zp
    have pr := Nat.cast_pos (α:=ℝ) |>.mpr (zp.trans rr)
    rw [ratio,sub_mul,one_mul,exp_sub,exp_log pr,le_div_iff₀ (exp_pos _),mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_le_log pp (Nat.cast_le.mpr rr.le)) sp)) pr.le
  rw [quota,exp_sub,←sum_fiberwise_of_maps_to (g := d) (t := G) (fun _ hi => mem_image_of_mem _ hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right t (exp_pos (s*log z)).le) rar.1)
  rw [div_eq_mul_inv,sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  refine le_trans (sum_le_sum (fun i (hi : i ∈ S.filter fun i => d i = r) =>
    (show (d i:ℝ)⁻¹ ≤ ratio s r / exp (s*log z) by rw [(mem_filter.mp hi).2];exact u r hr))) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (rar.2 r)
    (div_nonneg (ratio_pos ..).le (exp_pos _).le)

theorem finite {s M : ℝ} (sp : 0 ≤ s) (h : s ≤ 1/2) (hy : 2 ≤ y) (zp : 0 < z)
    (rar : Rare d F y z M) (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (per : ∀ i ∈ F, d i ∣ H)
    {order : ℕ → ℕ} {C : ℕ → ℝ} (ge : y ≤ n)
    (caps : ∀ p ∈ past n \ past y, Allow d F p (C p) ∧ 0 < order p)
    (cover : ∀ t : ℕ, ∃ i ∈ F, t ≡ a i [MOD d i]) :
    (vacancies d a F z H:ℝ) ≤ H * (expenses n y n order C + M*quota s y z) := by
  rw [mul_add]
  exact (truncate (fun i hi => (size i hi).1) per z y).trans
    (add_le_add (bound size per ge caps cover)
      (mul_le_mul_of_nonneg_left (rankin sp h hy zp rar) (by positivity)))

#print axioms finite
end
end Protected.Moment
