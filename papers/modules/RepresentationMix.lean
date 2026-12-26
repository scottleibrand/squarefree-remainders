import RepresentationVolume

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Repeated addition of a distribution giving positive mass to 1 and 2
approaches the uniform distribution on the entire finite cyclic group.
This version allows an arbitrarily small fixed relative upper error. -/
variable {G : Type*} [Fintype G] [AddCommGroup G] {f g : G → ℝ}
  {M c : ℝ}

lemma contraction (hf : Prob f) (hg : Prob g) (floor : ∀ x, c ≤ f x)
    (cp : 0 < c) (bd : ∀ y, g y ≤ M) (big : 1+δ ≤ (Fintype.card G:ℝ)*M) (z : G) :
    mix f g z ≤ M - c*δ := by
  have h : ∑ x, c*(M-g (z-x)) ≤ ∑ x, f x*(M-g (z-x)) := sum_le_sum
    (fun x _ => mul_le_mul_of_nonneg_right (floor x) (sub_nonneg.mpr (bd _)))
  have a : ∑ x, g (z-x) = 1 := (Equiv.subLeft z).sum_comp g |>.trans hg.mass
  rw [← mul_sum,sum_sub_distrib,a,sum_const,card_univ,nsmul_eq_mul] at h
  simp_rw [mul_sub (f _),sum_sub_distrib,← sum_mul,hf.mass] at h
  unfold mix
  linarith only [h,mul_le_mul_of_nonneg_left big cp.le]

theorem mixing (hf : Prob f) (positive : ∀ z, 0 < walk f m z) (dp : 0 < δ) :
    ∃ j : ℕ, ∀ z, walk f j z ≤ (1+δ)/(Fintype.card G:ℝ) := by
  obtain ⟨z,_,h⟩ := exists_min_image univ (walk f m) univ_nonempty
  let c := walk f m z
  have cp : 0 < c := positive _
  have rp : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_contra! bad
  have step (k : ℕ) : ∀ z, walk f (m*k) z ≤ 1 - (k:ℝ)*(c*δ) := by
    induction k with
    | zero =>
      intro y
      simp only [mul_zero,walk,atom,Nat.cast_zero,zero_mul,sub_zero]
      exact flag_le_one _
    | succ k ih =>
      obtain ⟨u,hu⟩ := bad (m*k)
      have t := (div_lt_iff₀ rp).mp (hu.trans_le (ih u))
      intro y
      rw [Nat.mul_succ,add_comm (m*k),walk_add]
      apply (contraction (δ:=δ) (hf.walk m) (hf.walk _) (fun x => h x (mem_univ _))
        cp ih (by linarith) y).trans
      push_cast
      exact le_of_eq (by ring)
  obtain ⟨k,large⟩ := exists_nat_gt (1/(c*δ))
  exact ((hf.walk (m*k)).pos z).not_gt
    (lt_of_le_of_lt (step k z) (by linarith [(div_lt_iff₀ (mul_pos cp dp)).mp large]))

theorem cyclic_mix {v : ZMod n → ℝ} [NeZero n]
    (h : Prob v) (one : 0 < v 1) (two : 0 < v 2) (dp : 0 < δ) :
    ∃ j : ℕ, ∀ k ≥ j, ∀ z, walk v k z ≤ (1+δ)/(n:ℝ) := by
  have pos (z : ZMod n) : 0 < walk v n z := by
    simpa using reach_add h one two z.val n (ZMod.val_lt z).le
  obtain ⟨j,hi⟩ := mixing h pos dp
  rw [ZMod.card] at hi
  exact ⟨j,fun _ ge => upper h ge hi⟩

end
end Representation
