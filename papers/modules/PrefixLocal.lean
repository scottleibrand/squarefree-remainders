import PrefixGrid

/-! A vanishing mean absolute error on full blocks is harmless on every fixed subinterval. -/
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

def discrepancy (g : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (h : ℕ) :=
  box h (fun i => |g (input h i)-P h i|)

def view (P : ℕ → ℕ → ℝ) (d b w : ℕ) :=
  box w (fun j => P (w+d) (b*2^w+j))

lemma cell_cost (g : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (lt : b < 2^d) (w : ℕ) :
    |cell g d b w - view P d b w| ≤ (2:ℝ)^d * discrepancy g P (w+d) := by
  rw [cell,view,discrepancy,box,box,box,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^w),← sum_sub_distrib,pow_add (2:ℝ) w d,
    ← mul_div_assoc,mul_comm ((2:ℝ)^w) ((2:ℝ)^d),mul_div_mul_left _ _ (by positivity : (2:ℝ)^d ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum_of_injOn (fun i => b*2^w+i)
  · exact fun _ _ _ _ e => Nat.add_left_cancel e
  · intro i m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (NoHit.slice_fit lt (mem_range.mp h) rfl)
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => abs_nonneg _

lemma front_cell (g : ℕ → ℝ) (w d : ℕ) :
    front d (w+d) g = cell g d (2^d-1) w := by
  have z : (2:ℕ)^(w+d) - 2^w = (2^d-1)*2^w := by
    rw [add_comm w d,pow_add,Nat.sub_mul,one_mul]
  rw [front,cut,Nat.add_sub_cancel,z,cell,box]

lemma front_limit (d : ℕ) (f : Tendsto (cell g d (2^d-1)) atTop (𝓝 a)) :
    Tendsto (fun h => front d h g) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds] at f ⊢
  intro ε ep
  obtain ⟨N,z⟩ := eventually_atTop.mp (f ε ep)
  filter_upwards [eventually_ge_atTop (N+d)] with h b
  rw [show h = h-d+d by omega,front_cell]
  exact z _ (by omega)

lemma transfer (lt : b < 2^d) (ap : ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ → ℕ → ℝ, (∀ᶠ h in atTop, discrepancy g P h ≤ ε) ∧
      ∀ᶠ w in atTop, |view P d b w-a| ≤ ε) :
    Tendsto (cell g d b) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  let δ := ε/(2^d+2)
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨P,q,s⟩ := ap δ dp
  filter_upwards [(tendsto_add_atTop_nat d).eventually q,s] with w v u
  rw [Real.dist_eq]
  have e : (2:ℝ)^d * δ + δ < ε := by
    have az : ((2:ℝ)^d+2)*δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [az,dp]
  exact (abs_sub_le _ (view P d b w) _).trans_lt ((add_le_add
    ((cell_cost g P lt w).trans (mul_le_mul_of_nonneg_left v (by positivity))) u).trans_lt e)

#print axioms transfer

end
end Stopping
