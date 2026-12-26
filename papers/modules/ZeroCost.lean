import ZeroSlice

/-! An explicit finite-height comparison for the no-success event at both ends. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open ZeroStatement (earlyModel lateModel)
variable {w d b L : ℕ}

lemma by_batch (g : ℕ → ℝ) (M N : ℕ) :
    ∑ i ∈ range (M*N), g i = ∑ b ∈ range M, ∑ j ∈ range N, g (b*N+j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma late_cost (cy : cycle B T) (e : h = w+(r+1)*T) (le : r ≤ h) :
    |block h (blank B h (h-r)) - lateModel B T r| ≤
      (1+(modulus B:ℝ)) / 2^w := by
  let L := (r+1)*T
  let g := frequency B L (r+1)
  have mul : (2:ℕ)^h = 2^L * 2^w := by rw [e,add_comm w,pow_add]
  have exactMul : (2:ℝ)^h = 2^L * 2^w := by exact_mod_cast mul
  have exactAvg : (2:ℝ)^h * lateModel B T r = ∑ b ∈ range (2^L), (2:ℝ)^w * g b := by
    rw [exactMul,late_eq,avg,← mul_sum,Nat.cast_pow,Nat.cast_ofNat]
    change _ * (_ / (2:ℝ)^L) = _
    rw [mul_comm ((2:ℝ)^L),mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^L ≠ 0)]
  rw [block,div_sub' (by positivity : (2:ℝ)^h ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^h),exactAvg,mul,by_batch,← sum_sub_distrib]
  rw [div_le_div_iff₀ (by positivity) (by positivity),exactMul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun b hb => slice_cost cy e (show h-r+(r+1)=h+1 by omega)
    (mem_range.mp hb))).trans_eq ?_
  rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma both_cost (cy : cycle B T) (ep : 0 < η) (r : ℕ) :
    ∀ᶠ h in atTop, |block h (blank B h r) - earlyModel B T r| ≤ η ∧
      |block h (blank B h (h-r)) - lateModel B T r| ≤ η := by
  obtain ⟨N,c⟩ := eventually_atTop.mp (powDecay (1+modulus B) ep)
  filter_upwards [powDecay (modulus B) ep,eventually_ge_atTop (N+(r+1)*T+r)] with h m u
  rw [Nat.succ_mul] at u
  have e : h = (h-(r+1)*T) + (r+1)*T := by rw [Nat.succ_mul];omega
  exact ⟨(early_cost cy (by omega)).trans m.le,
    (late_cost cy e (by omega)).trans (c _ (by rw [Nat.succ_mul];omega)).le⟩

#print axioms both_cost

end
end NoHit
