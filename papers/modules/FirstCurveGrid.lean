import FirstCurvePiece

/-! A stop between two grid points has a predicted average between them.
The weighting uses the two sample sizes. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}


def mass (B T r m : ℕ) : ℝ :=
  2*(count T r:ℝ) * lateModel B T r - ∑ j ∈ range m, rate B T r j

def bridge (B T r m u w : ℕ) : ℝ :=
  2^w * mass B T r m - u * rate B T r m

lemma grid_mass (B : ℕ) (le : m ≤ count T r) :
    (2*(count T r:ℝ)-m) * lateModel B T r ≤ mass B T r m ∧
      mass B T r m ≤ (2*(count T r:ℝ)-m) * peak B T r := by
  obtain ⟨a,b⟩ := grid_range B le
  change _ ≤ mass B T r m / (2*(count T r:ℝ)-m) at a
  change mass B T r m / (2*(count T r:ℝ)-m) ≤ _ at b
  rw [le_div_iff₀ (denom le),mul_comm] at a
  rw [div_le_iff₀ (denom le),mul_comm] at b
  exact ⟨a,b⟩

lemma split_size (e : h = w+(r+1)*T) :
    (2:ℝ)^h = 2^w * (count T r:ℝ) := by
  rw [e,count,pow_add,Nat.cast_pow,Nat.cast_ofNat]

lemma stop_size (e : h = w+(r+1)*T) (stop : N + (m*2^w+u) = 2^(h+1)) :
    (N:ℝ) = (2*(count T r:ℝ) - m) * 2^w - u := by
  have a : (N:ℝ) + (m*2^w + (u:ℝ)) = 2^(h+1) := by exact_mod_cast stop
  rw [pow_succ,split_size e] at a
  linarith only [a]

lemma grid_hit (e : h = w+(r+1)*T) (le : m ≤ count T r)
    (stop : N + (m*2^w+0) = 2^(h+1)) (B : ℕ) :
    bridge B T r m 0 w = N * point B T r m := by
  have pos := denom le
  rw [bridge,stop_size e stop,Nat.cast_zero,zero_mul,sub_zero,sub_zero,point]
  change _ = _ * (mass B T r m / (2*(count T r:ℝ) - m))
  field_simp

lemma bridge_range (e : h = w+(r+1)*T) (le : m ≤ count T r)
    (fit : m = count T r → u = 0) (last : u ≤ 2^w)
    (stop : N + (m*2^w+u) = 2^(h+1)) (B : ℕ) :
    N * lateModel B T r ≤ bridge B T r m u w ∧
      bridge B T r m u w ≤ N * peak B T r := by
  rcases Nat.eq_zero_or_pos u with rfl|p
  · rw [grid_hit e le stop]
    exact ⟨mul_le_mul_of_nonneg_left (grid_range B le).1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (grid_range B le).2 (Nat.cast_nonneg _)⟩
  have lt : m+1 ≤ count T r := lt_of_le_of_ne le (fun x => p.ne' (fit x))
  have v : 0 ≤ (2:ℝ)^w-u := sub_nonneg.mpr (by exact_mod_cast last)
  have step : mass B T r (m+1) = mass B T r m - rate B T r m := by
    rw [mass,mass,sum_range_succ];ring
  obtain ⟨a,b⟩ := grid_mass B le
  obtain ⟨c,d⟩ := grid_mass B lt
  rw [step,Nat.cast_add,Nat.cast_one] at c d
  rw [bridge,stop_size e stop]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a v,
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) u)]
  linarith only [mul_le_mul_of_nonneg_left b v,
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) u)]

#print axioms grid_hit
#print axioms bridge_range

end
end FirstCurve
