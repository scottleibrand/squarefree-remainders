import SpreadFlat

/-! For finitely many small moduli the previous asymptotic argument
is unnecessary. Any additive walk on Z/nZ giving positive probability
to both 1 and 2 eventually has all atoms at most 2/n. -/
namespace Spread
open Finset Real Filter
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [Fintype G] [AddCommGroup G] {f g : G → ℝ}
  {M c : ℝ} {a b : G} {m : ℕ}

lemma enters (hf : Prob f) (hg : Prob g) (fa : 0 < f a) (gb : 0 < g b) :
    0 < mix f g (a+b) := by
  have h : f a * g (a+b-a) ≤ mix f g (a+b) :=
    single_le_sum (f:=fun x => f x * g (a+b-x))
      (fun _ _ => mul_nonneg (hf.pos _) (hg.pos _)) (mem_univ _)
  rw [add_sub_cancel_left] at h
  exact (mul_pos fa gb).trans_le h

lemma upper (hf : Prob f) {j : ℕ} (le : m ≤ j)
    (h : ∀ z, walk f m z ≤ M) (z : G) : walk f j z ≤ M := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [walk_add,mix_comm]
  exact mix_bound (hf.walk k) h _

lemma contract (hf : Prob f) (hg : Prob g) (floor : ∀ x, c ≤ f x)
    (cp : 0 < c) (bd : ∀ y, g y ≤ M) (big : 2 ≤ (Fintype.card G:ℝ)*M) (z : G) :
    mix f g z ≤ M - c := by
  have h : ∑ x, c*(M-g (z-x)) ≤ ∑ x, f x*(M-g (z-x)) := sum_le_sum
    (fun x _ => mul_le_mul_of_nonneg_right (floor x) (sub_nonneg.mpr (bd _)))
  have a : ∑ x, g (z-x) = 1 := (Equiv.subLeft z).sum_comp g |>.trans hg.mass
  rw [← mul_sum,sum_sub_distrib,a,sum_const,card_univ,nsmul_eq_mul] at h
  simp_rw [mul_sub (f _),sum_sub_distrib,← sum_mul,hf.mass] at h
  unfold mix
  linarith only [h,mul_le_mul_of_nonneg_left big cp.le]

theorem uniform (hf : Prob f) (positive : ∀ z, 0 < walk f m z) :
    ∃ j : ℕ, ∀ z, walk f j z ≤ 2/(Fintype.card G:ℝ) := by
  obtain ⟨z,_,h⟩ := exists_min_image univ (walk f m) univ_nonempty
  let c := walk f m z
  have cp : 0 < c := positive _
  have rp : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_contra! bad
  have step (k : ℕ) : ∀ z, walk f (m*k) z ≤ 1 - (k:ℝ)*c := by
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
      apply (contract (hf.walk m) (hf.walk _) (fun x => h x (mem_univ _))
        cp ih (by linarith) y).trans
      push_cast
      exact le_of_eq (by ring)
  obtain ⟨k,large⟩ := exists_nat_gt (1/c)
  exact ((hf.walk (m*k)).pos z).not_gt
    (lt_of_le_of_lt (step k z) (by linarith [(div_lt_iff₀ cp).mp large]))

variable {n : ℕ} [NeZero n] {v : ZMod n → ℝ}

lemma reach_add (h : Prob v) (one : 0 < v 1) (two : 0 < v 2)
    (k m : ℕ) (le : k ≤ m) : 0 < walk v m (m+k) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [walk,atom,flag]
  | succ m ih =>
    rw [walk]
    cases k with
    | zero =>
      rw [show ((m+1:ℕ):ZMod n) + ((0:ℕ):ZMod n) = 1+(m+((0:ℕ):ZMod n)) by push_cast;ring]
      exact enters h (h.walk m) one (ih 0 (by omega))
    | succ j =>
      rw [show ((m+1:ℕ):ZMod n) + ((j+1:ℕ):ZMod n) = 2+(m+(j:ZMod n)) by push_cast;ring]
      exact enters h (h.walk m) two (ih j (by omega))

theorem mix_point (h : Prob v) (one : 0 < v 1) (two : 0 < v 2) :
    ∃ j : ℕ, ∀ z, walk v j z ≤ 2/(n:ℝ) := by
  have pos (z : ZMod n) : 0 < walk v n z := by
    simpa using reach_add h one two z.val n (ZMod.val_lt z).le
  simpa only [ZMod.card] using uniform h pos

end
end Spread
