import PrefixCell

/-! For bounded observations it suffices to treat each fixed binary grid. Approximate any stopping point by rounding down. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

def unit (g : ℕ → ℝ) := ∀ j : ℕ, 0 ≤ g (2*j+1) ∧ g (2*j+1) ≤ 1

lemma rounded (ok : unit g) (pos : 0 < m) (lt : i < 2^w) :
    |firstN g (m*2^w+i)-firstN g (m*2^w)| ≤ 1/(m:ℝ) := by
  let M := m * 2^w
  have p : (0:ℝ) < M := by unfold M;positivity
  have v : 0 ≤ firstN g M ∧ firstN g M ≤ 1 :=
    DyadicEdge.in_avg (g:=fun j => g (2*j+1)) (by unfold M;positivity) (fun j _ => ok j)
  let tail := ∑ j ∈ range i, g (2*(M+j)+1)
  have a : 0 ≤ tail ∧ tail ≤ (i:ℝ) := DyadicEdge.interval_sum i (fun _ _ => ok _)
  have e : firstN g (M+i) - firstN g M =
      (tail - i*firstN g M) / (M+(i:ℝ)) := by
    have c : (M:ℝ)*firstN g M = ∑ j ∈ range M, g (2*j+1) := mul_div_cancel₀ _ p.ne'
    rw [firstN,sum_range_add,Nat.cast_add,← c,div_sub' (by positivity : (M+(i:ℝ)) ≠ 0)]
    unfold tail
    ring
  change |firstN g (M+i)-firstN g M| ≤ _
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < M+(i:ℝ))]
  have l : |tail-i*firstN g M| ≤ (i:ℝ) := by
    rw [abs_le]
    have x := mul_le_mul_of_nonneg_left v.2 (Nat.cast_nonneg (α:=ℝ) i)
    have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) v.1
    constructor <;> linarith only [x,y,a.1,a.2]
  refine (div_le_div_of_nonneg_right l (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact le_add_of_le_of_nonneg (by exact_mod_cast Nat.mul_le_mul_left m lt.le) (Nat.cast_nonneg _)

lemma grid (ok : unit g) (z0 : Tendsto (fun h => block h g) atTop (𝓝 z))
    (con : ∀ d b : ℕ, 0 < b → b < 2^d → Tendsto (cell g d b) atTop (𝓝 z)) :
    Tendsto (firstN g) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨d,dp⟩ := (NoHit.powDecay 1 (half_pos ep)).exists
  have each : ∀ᶠ w in atTop, ∀ m ∈ Ico (2^d) (2^(d+1)),
      |firstN g (m*2^w)-z| < ε/2 := by
    rw [eventually_all_finset]
    intro m hm
    have a := (mem_Ico.mp hm).1
    have l := dyadic_limit z0 con m ((show 0 < 2^d by positivity).trans_le a)
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp l (ε/2) (half_pos ep))
  obtain ⟨N,c⟩ := eventually_atTop.mp each
  filter_upwards [eventually_ge_atTop (2^(N+d))] with n le
  let h := Nat.log 2 n
  let w := h-d
  have p : 0 < n := lt_of_lt_of_le (by positivity) le
  have u : N+d ≤ h := Nat.le_log_of_pow_le (by decide) le
  have e : d+w=h := Nat.add_sub_of_le (by omega)
  have lo : 2^d ≤ n/2^w := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [← pow_add,e];exact Nat.pow_log_le_self 2 p.ne')
  have hi : n/2^w < 2^(d+1) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [← pow_add,show d+1+w=h+1 by omega];exact Nat.lt_pow_succ_log_self (by decide) _)
  have r := rounded ok (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^d) lo)
    (Nat.mod_lt n (show 0 < (2:ℕ)^w by positivity))
  rw [Nat.div_add_mod'] at r
  have sm : 1/((n/2^w:ℕ):ℝ) ≤ 1/(2:ℝ)^d :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo)
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add ((r.trans sm).trans_lt dp) (c w (by omega) _ (mem_Ico.mpr ⟨lo,hi⟩)))
    (add_halves ε))

#print axioms grid

end
end Stopping
