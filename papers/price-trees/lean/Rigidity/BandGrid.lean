import Rigidity.BandCell

/-! Integer correction windows lie strictly above their old cell
and remain within a fixed number of new cells. Windows at a common
scale are disjoint even with both endpoints included. -/

namespace Rigidity
open Finset Real
noncomputable section

def bandGrid {k : ℕ} (C : ℝ) (high : Fin (k-1) → ℕ) :=
  fun i => ⌈C * Real.exp (high i)⌉₊

private theorem band_equal_windows {d : ℕ} (N : Fin d → ℕ)
    {i j : Fin d} (h : i < j) (he : N i = N j) (hp : 0 < N j) :
    Disjoint (gridWindow N i) (gridWindow N j) := by
  have he' : gridBase N i + 5 * N j ≤ gridBase N j := by
    rw [gridBase,gridBase,he,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply disjoint_left.mpr
  intro x hi hj
  have hl := (mem_Icc.mp hi).2
  have hu := (mem_Icc.mp hj).1
  omega

theorem band_grid {k : ℕ} {C α δ : ℝ} {G : ℕ} (hc : 1 ≤ C) (ha : 0 < α)
    (hd : 0 < δ) (hC : 4*(k:ℝ) ≤ δ*C)
    (hG : (5*(k:ℝ)+2)*(C+1) ≤ Real.exp G) (high : Fin (k-1) → ℕ)
    (hl : ∀ i, 2*((k-1:ℕ):ℝ)*3^(k-1:ℕ) ≤ α * Real.exp (high i)) :
    let N := bandGrid C high
    (∀ i, 0 < N i) ∧ gridLarge N α ∧
    (∀ i, 4*(k:ℝ)*Real.exp (high i) ≤ δ*N i) ∧
    Real.log (gridVolume N) ≤ (∑ i, ((high i:ℝ)+Real.log (C+1))) ∧
    (∀ i, ∀ x ∈ gridWindow N i, 0 < x ∧ high i < bandGrade x ∧ bandGrade x ≤ high i + G) ∧
    (∀ i j, i ≠ j → high i = high j → Disjoint (gridWindow N i) (gridWindow N j)) := by
  intro N
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hp (i : Fin (k-1)) : 0 < N i :=
    Nat.ceil_pos.mpr (mul_pos hc' (exp_pos _))
  have hr (i : Fin (k-1)) : (0:ℝ) < N i := Nat.cast_pos.mpr (hp i)
  have he (i : Fin (k-1)) : C * exp (high i) ≤ N i := Nat.le_ceil _
  have hlo (i : Fin (k-1)) : exp (high i) ≤ N i :=
    le_trans (le_mul_of_one_le_left (exp_pos _).le hc) (he i)
  have hup (i : Fin (k-1)) : (N i:ℝ) ≤ (C+1)*exp (high i) := by
    have h1 : 1 ≤ exp (high i) := one_le_exp (Nat.cast_nonneg _)
    rw [add_mul,one_mul]
    exact le_trans (Nat.ceil_lt_add_one (mul_pos hc' (exp_pos _)).le).le
      (add_le_add_right h1 _)
  refine ⟨hp,fun i => (hl i).trans (mul_le_mul_of_nonneg_left (hlo i) ha.le),?_,?_,?_,?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_right hC (exp_pos _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he i) hd.le)
  · rw [gridVolume,log_prod (fun i _ => (hr i).ne')]
    refine sum_le_sum fun i _ => (log_le_log (hr i) (hup i)).trans_eq ?_
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp,add_comm]
  · intro i x hx
    obtain ⟨hlo',hup'⟩ := mem_Icc.mp hx
    obtain ⟨hbase,hbound⟩ := gridBase_bounds N i
    have hnx : N i < x := by have := hp i; omega
    have hx0 := (hp i).trans hnx
    have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx0
    refine ⟨hx0,Nat.lt_ceil.mpr ((lt_log_iff_exp_lt hx').mpr
      ((hlo i).trans_lt (Nat.cast_lt.mpr hnx))),?_⟩
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add,log_le_iff_le_exp hx',exp_add,mul_comm]
    have hxu : x ≤ (5*k+2)*N i := by
      rw [add_mul]
      have h := Nat.mul_le_mul_right (N i) (by omega : 5*(k-1) ≤ 5*k)
      omega
    calc
      (x:ℝ) ≤ (5*(k:ℝ)+2)*N i := by exact_mod_cast hxu
      _ ≤ (5*(k:ℝ)+2)*((C+1)*exp (high i)) :=
        mul_le_mul_of_nonneg_left (hup i) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hG (exp_pos _).le
  · intro i j hij he'
    have heq : N i = N j := by simp [N,bandGrid,he']
    rcases lt_or_gt_of_ne hij with h|h
    · exact band_equal_windows N h heq (hp j)
    · exact (band_equal_windows N h heq.symm (hp i)).symm

end
end Rigidity
