import FibreFirst

/-! The second moment on a shorter interval recovers the cost of all patterns, even if the favorable endpoints were different. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma pay (w u y z : ℝ) (wp : 0 ≤ w) (yp : 0 < y) (cp : 0 < C)
    (h : w*y ≤ z^2*u) (h2 : u^2 ≤ (C*y^β)*(72*y*z*w*z)) :
    w*y^(1-β) ≤ 72*C*z^6 := by
  rcases eq_or_lt_of_le wp with e|p
  · rw [← e,zero_mul];positivity
  have a := pow_le_pow_left₀ (mul_nonneg wp yp.le) h 2
  rw [mul_pow (z^2)] at a
  have b := a.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have r : 0 < w*y*y^β := by positivity
  apply le_of_mul_le_mul_right _ r
  apply le_trans _ (b.trans_eq (by ring))
  exact le_of_eq (by
    rw [rpow_sub yp,rpow_one]
    have g := Real.rpow_pos_of_pos yp β
    field_simp)

lemma scaled_moment (ep : 0 < ε) (bound : globalCount (target Nat.Prime c) β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ k ∈ scales L,
      (∑ n ∈ losses Nat.Prime c k, votes c L (tenth L) n)^2 ≤
      (C*((2:ℝ)^k)^β)*(72*2^k*size L ε*mass c L (tenth L)*size L ε) := by
  obtain ⟨C,cp,good⟩ := bound
  refine ⟨C,cp,?_⟩
  filter_upwards [budget ep ep] with L g
  intro k hk
  obtain ⟨hkl,h,_⟩ := mem_filter.mp hk
  have kl := Nat.le_of_lt_succ (mem_range.mp hkl)
  have sm := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (h.trans (Nat.pow_le_pow_right (by decide) kl))
  let A := losses Nat.Prime c k
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (votes c L (tenth L))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have u := good (2^k) (by positivity) A (fun _ hn => (mem_Ioc.mp (mem_filter.mp hn).1).2)
    (fun _ hn => (mem_filter.mp hn).2)
  have v := second ep h (A:=A) (fun _ hn => (mem_Ioc.mp (mem_filter.mp hn).1).2)
    (g _ sm) c
  rw [Nat.cast_pow,Nat.cast_ofNat] at u v
  apply cs.trans
  apply mul_le_mul u (v.trans _) (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have t := size_pos L ε
  have z := mass_nn c L (tenth L)
  have a : ((2:ℝ)^k)^ε ≤ size L ε := rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by norm_num) kl) ep.le
  gcongr

theorem window_mass (h : windowInput) (ep : 0 < ε) (bt : β < 1)
    (bound : globalCount (target Nat.Prime c) β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      mass c L (tenth L) * size L (211/250*(1-β)) ≤ C*size L (6*ε) := by
  obtain ⟨C,cp,g⟩ := scaled_moment ep bound
  refine ⟨32^(1-β)*72*C,by positivity,?_⟩
  filter_upwards [g,common_scale h ep] with L good find
  obtain ⟨k,hk,w⟩ := find c
  rw [twice] at w
  have sub := pay _ _ _ _ (mass_nn ..) (by positivity : 0 < (2:ℝ)^k)
    cp w (good k hk)
  have t := rpow_le_rpow (size_pos ..).le (mem_filter.mp hk).2.2 (sub_nonneg.mpr bt.le)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at t
  have e : size L (211/250*(1-β)) = size L (211/250)^(1-β) := Real.rpow_mul (by positivity) _ _
  rw [e]
  apply (mul_le_mul_of_nonneg_left t (mass_nn c L (tenth L))).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left sub (by positivity : (0:ℝ) ≤ 32^(1-β))).trans_eq
  rw [size_pow, show ε*↑(6:ℕ) = 6*ε by push_cast;ring]
  ring

end
end ShiftGap.Price.Fibre
