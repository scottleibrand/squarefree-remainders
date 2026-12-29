import LevelSplit

/-! The probability of a tie within a bounded number of further
steps vanishes at every sufficiently deep level. -/
namespace Ties
open Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {p μ ν : Word → ℝ} {d lo hi : ℝ}

theorem TrialInput.smaller (h : TrialInput p ν) (e : ∀ i, μ i ≤ ν i) :
    TrialInput p μ := by
  intro D
  obtain ⟨B,J,K,test⟩ := h D
  refine ⟨B,J,K,fun m n f => ?_⟩
  obtain ⟨L,c,hc,run⟩ := test m n f
  refine ⟨L,c,hc,fun W a b => ?_⟩
  obtain ⟨V,u,P,o,z⟩ := run W a b
  exact ⟨V,u,P,o,fun v w => (mul_le_mul_of_nonneg_left (e _) hc.le).trans (z v w)⟩

theorem vanishing (h : Distribution μ) (H : Growth p) (hd : 0 < d)
    (a : 0 < lo) (b : 0 < hi) (low : ∀ i, lo*(p i)^(-d) ≤ μ i)
    (high : ∀ i, μ i ≤ hi*(p i)^(-d)) (r : TrialInput p μ) (D : ℕ) :
    Tendsto (share μ (Tied p D)) atTop (𝓝 0) := by
  obtain ⟨B,m,u,R⟩ := rare_blocks r D
  refine tendsto_order.mpr ⟨fun y e => Eventually.of_forall
    (fun k => e.trans_le (sum_nonneg (fun i _ => h.nonneg i))),?_⟩
  intro ε v
  obtain ⟨n,l⟩ := choose_distance hd a b u (half_pos v)
  obtain ⟨k,t⟩ := eventually_atTop.mp (R n (ε/2) (half_pos v))
  apply eventually_atTop.mpr
  refine ⟨k+n+B,fun j e => ?_⟩
  have y : j = (j-B-n)+n+B := by omega
  rw [y]
  exact (marked_share h H hd a b low high _ n B D m).trans_lt
    ((add_lt_add (t (j-B-n) (by omega)) l).trans_eq (add_halves ε))

#print axioms TrialInput.smaller
#print axioms vanishing
end
end Ties
