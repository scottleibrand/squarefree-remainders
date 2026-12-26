import RepresentationMix

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Identify a complete-period average with a sum of independent
steps, without assuming independence between primes. -/

def jump (M T : ℕ) (z : ZMod M) :=
  (∑ i ∈ range T, flag ((2:ZMod M)^(1+i) = z)) / T

variable {M : ℕ} [NeZero M]

lemma jump_sum (M T : ℕ) [NeZero M] (v : ZMod M → ℝ) :
    (T:ℝ)*(∑ x, jump M T x * v x) =
      ∑ i ∈ range T, v ((2:ZMod M)^(1+i)) := by
  by_cases tp : T = 0
  · simp [tp]
  rw [mul_sum]
  have eq (z : ZMod M) :
      (T:ℝ)*(jump M T z * v z) =
        ∑ i ∈ range T, flag ((2:ZMod M)^(1+i) = z)*v z := by
    rw [jump,← sum_mul]
    field_simp
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [flag,ite_mul]

lemma jump_prob (M : ℕ) [NeZero M] (tp : 0 < T) : Prob (jump M T) := by
  refine ⟨fun x => div_nonneg (sum_nonneg fun _ _ => nn _) (by positivity),?_⟩
  apply mul_left_cancel₀ (by positivity : (T:ℝ) ≠ 0)
  simpa using jump_sum M T (fun _ => 1)

omit [NeZero M] in
lemma jump_pos (tp : 0 < T) (i : ℕ) (hi : i < T) :
    0 < jump M T ((2:ZMod M)^(1+i)) := by
  have b := single_le_sum (f:=fun j => flag ((2:ZMod M)^(1+j) = (2:ZMod M)^(1+i)))
    (fun _ _ => nn _) (mem_range.mpr hi)
  exact div_pos (lt_of_lt_of_le (by simp) b) (by positivity)

omit [NeZero M] in
lemma jumps (tp : 0 < T) (per : 2^T ≡ 1 [MOD M]) :
    0 < jump M T 1 ∧ 0 < jump M T 2 := by
  have first := jump_pos (M:=M) tp (T-1) (by omega)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at per
  rw [show 1+(T-1) = T by omega,per] at first
  exact ⟨first,by simpa using jump_pos (M:=M) tp 0 tp⟩

lemma mix_apply (f g v : ZMod M → ℝ) :
    ∑ z, mix f g z * v z = ∑ x, f x * ∑ y, g y * v (x+y) := by
  simp only [mix,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  change f x*(g y*v (x+y)) = f x*g (x+y-x)*v (x+y)
  rw [add_sub_cancel_left,mul_assoc]

theorem jump_law (k T : ℕ) (v : ZMod M → ℝ) :
    ∑ w ∈ tuples T k, v (shift w) =
      (T:ℝ)^k * ∑ z, walk (jump M T) k z * v z := by
  induction k generalizing v with
  | zero => simp [tuples,walk,atom,flag,ite_mul]
  | succ k ih =>
    let g := fun x : ZMod M => ∑ y, walk (jump M T) k y * v (x+y)
    rw [tuples_sum,walk,mix_apply,pow_succ,mul_assoc,jump_sum M T g,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [shift_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    exact ih (fun y => v ((2:ZMod M)^(1+i)+y))

end
end Representation
