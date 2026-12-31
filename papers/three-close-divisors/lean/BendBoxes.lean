import BendSum
namespace TripleBend
open Classical Real Finset CapHistory
noncomputable section

lemma slotBox (T : ℝ) {N U : ℕ} (hu : N < U) (f : ℕ → ℕ → ℝ)
    (p : ∀ k m, 0 ≤ f k m) :
    (∑ a ∈ slots T N, f a.1 a.2) ≤
      ∑ k ∈ range (U+1), ∑ m ∈ range (⌊U*log 3⌋₊+1), f k m := by
  let i (a : Slot N) : ℕ × ℕ := (a.1.val,a.2.val)
  have inj : Function.Injective i := fun a b e =>
    Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have sub : (slots T N).image i ⊆ range (U+1) ×ˢ range (⌊U*log 3⌋₊+1) := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have e := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (show (N:ℝ) ≤ U by exact_mod_cast hu.le) (log_pos (by norm_num : (1:ℝ)<3)).le)
    exact mem_product.mpr ⟨mem_range.mpr (by change a.1.val < U+1;have := a.1.isLt;omega),
      mem_range.mpr (lt_of_lt_of_le a.2.isLt (Nat.succ_le_succ e))⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun t => f t.1 t.2)
    sub (fun _ _ _ => p _ _)
  rw [sum_image inj.injOn,sum_product] at h
  exact h

lemma boxSum (T : ℝ) {d w : ℝ} (hd : 0 < d) (hw : 0 < w) (c : ℝ) (U : ℕ) :
    (∑ n ∈ range U, ∑ a ∈ slots T n,
      exp (-|d*a.1.val-c|) * exp (-(w*a.2.val))) ≤
      exp slack * spread (log 3) * spread d * spread w := by
  let K (k : ℕ) := exp (-|d*k-c|)
  let M (m : ℕ) := exp (-(w*m))
  let H (k m : ℕ) := T+toll*k+3*m
  let R (n : ℕ) (k m : ℕ) := exp (-|log 3*n-H k m|)
  have g := log_pos (by norm_num : (1:ℝ)<3)
  let J := ⌊U*log 3⌋₊+1
  have B (n) (hn : n ∈ range U) :
      (∑ a ∈ slots T n, K a.1*M a.2) ≤
      ∑ k ∈ range (U+1), ∑ m ∈ range J, (exp slack*K k*M m)*R n k m := by
    refine le_trans ?_ (slotBox T (mem_range.mp hn)
      (fun k m => exp slack*K k*M m*R n k m)
      (fun k m => by unfold K M R;positivity))
    refine sum_le_sum fun a ha => ?_
    have h : balanced n T a.1 a.2 := (mem_filter.mp ha).2
    have r : |log 3*n-H a.1 a.2| ≤ slack := by
      unfold H
      rw [abs_of_nonpos (by linarith [h.1] : log 3*n-(T+toll*a.1.val+3*a.2.val) ≤ 0)]
      linarith [h.2]
    have z : 1 ≤ exp slack*R n a.1 a.2 := by
      unfold R
      rw [←exp_add];exact one_le_exp_iff.mpr (by linarith)
    apply (le_mul_of_one_le_left (by unfold K M;positivity : 0 ≤ K a.1*M a.2) z).trans_eq
    ring
  refine (sum_le_sum B).trans ?_
  rw [sum_comm]
  have ms : (∑ m ∈ range J, M m) ≤ spread w := by
    have e := gridSum hw 0 J
    simpa [M,abs_of_nonneg (mul_nonneg hw.le (Nat.cast_nonneg _))] using e
  have u (k : ℕ) :
      (∑ n ∈ range U, ∑ m ∈ range J, exp slack*K k*M m*R n k m) ≤
      exp slack*K k*spread w*spread (log 3) := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ms (by unfold K;positivity)) (spreadPos g).le)
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun m _ => ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (gridSum g (H k m) U)
      (by unfold K M;positivity)
  apply (sum_le_sum (fun k _ => u k)).trans
  rw [←sum_mul,←sum_mul,←mul_sum]
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gridSum hd c (U+1))
      (exp_pos slack).le) (spreadPos hw).le) (spreadPos g).le
  apply e.trans_eq;ring

end
end TripleBend
#print axioms TripleBend.boxSum
