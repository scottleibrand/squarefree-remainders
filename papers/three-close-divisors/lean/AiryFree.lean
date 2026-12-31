import AiryQuadratic
noncomputable section
open MeasureTheory Real Set

namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h c C D T S : ℝ} {k : ℕ}

theorem amount_formula (hc : 0 < c) (hh : 0 < h) (C D A e : ℝ) (k : ℕ) :
    amount C A h c k * (exp e * amount D A h c k) =
      (4/c^5*C*D/h)*exp (e+4*(k*(3*A*h^2))) := by
  have q : exp (4*(k*(3*A*h^2))) = grow A h k ^ 4 := by
    rw [grow,← exp_nat_mul];norm_num
  rw [exp_add,q]
  unfold amount
  have hp : 0 < c*h := by positivity
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem reserved (ha : 0 < α) (hu : 0 < u) (j : ℕ → Jump m α A u v M)
    (i k n : ℕ) :
    Jump.bill j i (k+k+(n+(k+k))) ≤ Jump.bill j (i+(k+k)) n + 4*k*energy A v := by
  rw [Jump.bill_add,Jump.bill_add j _ n]
  have l := bill_le ha hu j i (k+k)
  have r := bill_le ha hu j (i+(k+k)+n) (k+k)
  push_cast at *
  linarith only [l,r]

theorem energy_pos (hA : 0 < A) (hv : 0 < v) : 0 < energy A v :=
  mul_pos (neg_pos.mpr z_neg) (rpow_pos_of_pos (by positivity) _)

def factor (α A v M c S T : ℝ) :=
  4/c^5 * exp (debit α A v M T + 4*S*(3*A+energy A v))

theorem factor_pos (hc : 0 < c) (α A v M S T : ℝ) : 0 < factor α A v M c S T := by
  unfold factor;positivity

theorem phase_cost (p : Phase u h c k) (ha : 0 < α) (hA : 0 < A) (hu : 0 < u)
    (hv : 0 < v) (time : k*h^2 ≤ S) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (j : ℕ → Jump m α A u v M) (i n : ℕ) (T : ℝ) :
    amount C A h c k *
        (exp (debit α A v M T - h^2*Jump.bill j (i+(k+k)) n) * amount D A h c k) ≤
      factor α A v M c S T * C * D / h *
        exp (-(h^2*Jump.bill j i (k+k+(n+(k+k))))) := by
  have cp := p.pos
  have hp := p.height
  have ep := energy_pos hA hv
  rw [amount_formula cp hp]
  have e := mul_le_mul_of_nonneg_left (reserved ha hu j i k n) (sq_nonneg h)
  have f := mul_le_mul_of_nonneg_right time (show 0 ≤ 3*A+energy A v by positivity)
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show
      debit α A v M T - h^2*Jump.bill j (i+(k+k)) n + 4*(k*(3*A*h^2)) ≤
      debit α A v M T + 4*S*(3*A+energy A v) + -(h^2*Jump.bill j i (k+k+(n+(k+k))))
        by linarith only [e,f])) (by positivity : 0 ≤ 4/c^5*C*D/h)).trans_eq ?_
  rw [exp_add,factor]
  ring

#print axioms amount_formula
#print axioms phase_cost
end AiryODE.Smoothing

namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h c C D T τ : ℝ} {n : ℕ} {f g : ℝ → ℝ}

def width (u τ : ℝ) := min 1 (u*τ/16)

theorem width_pos (hu : 0 < u) (ht : 0 < τ) : 0 < width u τ :=
  lt_min one_pos (by positivity)

theorem split (hu : 0 < u) (ht : 0 < τ) (hh : 0 < h) (small : 8*h^2 ≤ τ)
    (hn : τ ≤ n*h^2) :
    ∃ k l : ℕ, n = k+k+(l+(k+k)) ∧ Phase u h (width u τ) k ∧ k*h^2 ≤ τ/4 := by
  let k := ⌈(τ/8)/h^2⌉₊
  have hp := sq_pos_of_pos hh
  have lo : τ/8 ≤ k*h^2 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hi : k*h^2 ≤ τ/4 := by
    have q := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ (τ/8)/h^2 by positivity)).le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at q
    unfold k;linarith only [q,small]
  have kp : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have eq : k+k+(k+k) ≤ n := by
    have a : ((k+k+(k+k):ℕ):ℝ) ≤ n := by
      apply (mul_le_mul_iff_left₀ hp).mp
      push_cast
      linarith only [hi,hn]
    exact_mod_cast a
  refine ⟨k,n-(k+k+(k+k)),by omega,
    ⟨hh,width_pos hu ht,min_le_left _ _,kp,?_⟩,hi⟩
  have z : width u τ ≤ u*τ/16 := min_le_right _ _
  linarith only [z,mul_le_mul_of_nonneg_left lo hu.le]

variable [IsLocallyFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]

theorem integrated (ha : 0 < α) (hA : 0 < A) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 ≤ M) (ht : 0 < τ) (hh : 0 < h) (hs : h ≤ 1) (small : 8*h^2 ≤ τ)
    (a : Bound h 1 0 C f) (b : Bound h 1 0 D g)
    (j : ℕ → Jump m α A u v M) (i : ℕ) (long : τ ≤ n*h^2) (time : n*h^3 ≤ T) :
    Integrable (fun x => f x * Jump.path j h g i n x) ρ ∧
      (∫ x, f x * Jump.path j h g i n x ∂ρ) ≤
        factor α A v M (width u τ) (τ/4) T*C*D/h * exp (-(h^2*Jump.bill j i n)) := by
  obtain ⟨k,l,e,p,ck⟩ := split hu ht hh small long
  have t : l*h^3 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show l ≤ n by omega))
      (by positivity : 0 ≤ h^3)).trans time
  obtain ⟨i',b'⟩ := p.combine ha hA hu hv hm hs a b j i t
  rw [e]
  exact ⟨i',b'.trans (phase_cost p ha hA hu hv ck a.Cnn b.Cnn j i l T)⟩

#print axioms integrated
end AiryODE.Smoothing

namespace AiryODE
open Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [IsLocallyFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
  {m : Model ρ X} {α A u v M H T τ C : ℝ} {n : ℕ}
  {f : ℝ → ℝ}

/-- A measurable nonnegative endpoint weight of at most scaled quadratic
growth. It need not vanish on negative inputs, which the kernel kills. -/
structure Quadratic (H C : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  Cnn : 0 ≤ C
  le : ∀ x, 0 ≤ x → f x ≤ C * (1+(x/H)^2)

theorem Quadratic.bound (a : Quadratic H C f) : Bound H⁻¹ 1 0 C f := by
  refine ⟨a.meas,a.nn,a.Cnn,?_⟩
  intro x hx
  simpa only [ramp_start,Smoothing.poly,one_pow,one_mul,div_eq_inv_mul] using a.le x hx

theorem quadratic_one (H : ℝ) : Quadratic H 1 (fun _ => 1) :=
  ⟨measurable_const,fun _ => zero_le_one,zero_le_one,fun x _ => by nlinarith [sq_nonneg (x/H)]⟩

theorem small_enough (ht : 0 < τ) (hH : 0 < H) (hN : max 1 (8/τ) ≤ H) :
    H⁻¹ ≤ 1 ∧ 8*(H⁻¹)^2 ≤ τ := by
  obtain ⟨p,q⟩ := max_le_iff.mp hN
  refine ⟨inv_le_one_of_one_le₀ p,?_⟩
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hH),mul_comm]
  exact ((div_le_iff₀ ht).mp q).trans (mul_le_mul_of_nonneg_right (by nlinarith) ht.le)

/-- The unrestricted endpoint upper bound for the true iterated integral.
There is no total-variation or common-span condition. -/
theorem quadratic_upper (m : Model ρ X) (ha : 0 < α) (hA : 0 < A)
    (hu : 0 < u) (hv : 0 < v) (hm : 0 ≤ M) (ht : 0 < τ) (T : ℝ) :
    ∃ K N : ℝ, 0 < K ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) (j : ℕ → Jump m α A u v M)
      (i n : ℕ), τ*H^2 ≤ n → n ≤ T*H^3 →
    ∀ {C D : ℝ} {f g : ℝ → ℝ}, Quadratic H C f → Quadratic H D g →
      let w := fun x => f x * Jump.path j H⁻¹ g i n x
      Integrable w ρ ∧ (∫ x, w x ∂ρ) ≤ K*C*D*H * exp (-(Jump.bill j i n / H^2)) := by
  refine ⟨_,max 1 (8/τ),factor_pos (width_pos hu ht) α A v M (τ/4) T,
    lt_max_of_lt_left one_pos,?_⟩
  intro H hH hN j i n l t C D f g a b
  obtain ⟨x,y⟩ := small_enough ht hH hN
  have lo : τ ≤ n*(H⁻¹)^2 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact l
  have hi : n*(H⁻¹)^3 ≤ T := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact t
  have q := integrated ha hA hu hv hm ht (inv_pos.mpr hH) x y a.bound b.bound j i lo hi
  rw [div_inv_eq_mul,inv_pow,mul_comm ((H^2)⁻¹),← div_eq_mul_inv] at q
  exact q

#print axioms quadratic_upper
end AiryODE
