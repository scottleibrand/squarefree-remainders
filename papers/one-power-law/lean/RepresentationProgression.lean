import RepresentationAnswer
import RepresentationLimitQuestion

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! A power-saving exceptional set misses a point in every progression.
This transfers estimates on almost all inputs to uniform estimates
between two periodic approximations. -/

lemma count_union {F G : ℕ → Prop} {α : ℝ} (f : globalCount F α) (g : globalCount G α) :
    globalCount (fun i => F i ∨ G i) α := by
  obtain ⟨A,ap,h⟩ := f
  obtain ⟨D,dp,c⟩ := g
  refine ⟨A+D,by positivity,?_⟩
  intro X xp S up either
  have one := h X xp (S.filter F) (fun i hi => up i (mem_filter.mp hi).1)
    (fun _ hi => (mem_filter.mp hi).2)
  have two := c X xp (S.filter fun i => ¬ F i) (fun i hi => up i (mem_filter.mp hi).1)
    (fun i hi => (either i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)
  rw [add_mul]
  exact le_trans (le_of_eq (by rw [← Nat.cast_add,card_filter_add_card_filter_not]))
    (add_le_add one two)

lemma unbounded_ratio (a : ℕ) (ap : 0 < a) (cp : 0 < C) :
    ∃ t : ℕ, 0 < t ∧ ((t^3:ℕ):ℝ) > C*((a*t^3:ℕ):ℝ)^((2:ℝ)/3) := by
  obtain ⟨t,gt⟩ := exists_nat_gt (C*(a:ℝ))
  have tp : (0:ℝ) < t := lt_trans (by positivity) gt
  refine ⟨t,by exact_mod_cast tp,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),show ((3:ℕ):ℝ)*(2/3) = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← mul_assoc]
  have le := rpow_le_self_of_one_le (show (1:ℝ) ≤ a by exact_mod_cast ap)
    (by norm_num : (2:ℝ)/3 ≤ 1)
  have hi := (mul_le_mul_of_nonneg_left le cp.le).trans_lt gt
  linarith only [mul_lt_mul_of_pos_right hi (by positivity : 0 < (t:ℝ)^2)]

lemma escapes {F : ℕ → Prop} (f : globalCount F (2/3)) (n : ℕ) (ap : 0 < a) :
    ∃ i : ℕ, ¬ F (n+a*i) := by
  obtain ⟨C,cp,c⟩ := f
  obtain ⟨t,tp,gt⟩ := unbounded_ratio (n+a) (by omega) cp
  by_contra! all
  let g := fun i => n+a*i
  have inj : Function.Injective g := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left ap (Nat.add_left_cancel eq)
  have bd (x) (hx : x ∈ (range (t^3)).image g) : x ≤ (n+a)*t^3 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_left _ (mem_range.mp hi).le)
  have z := c ((n+a)*t^3) (by positivity) _ bd (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact all i)
  rw [card_image_of_injOn inj.injOn,card_range] at z
  exact gt.not_ge z

lemma model_repeat (dv : modulus B ∣ a) (n i : ℕ) :
    model B T k n = model B T k (n+a*i) := by
  apply periodic _ T k
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left dv _

end
end Representation
