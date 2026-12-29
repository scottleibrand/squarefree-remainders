import Rigidity.HistoryMoment
import Rigidity.ReverseEntropy

/-! Uniform small-parameter estimate in the tree-transfer argument.
The cutoff depends on the finite family of laws and the accuracy only.
It works for every equivalence relation at once, including coarsenings
with zero entropy. No logarithm of an atom of mass zero is divided by. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {Z : Type} [Fintype Z]

theorem compatibleMass_unit (r : HistoryLaw Z) (R : Z → Z → Prop) (x : Z) :
    0 ≤ compatibleMass r R x ∧ compatibleMass r R x ≤ 1 := by
  constructor
  · exact sum_nonneg fun y _ => by split <;> simp [r.nonneg]
  · refine le_trans ?_ r.total.le
    exact sum_le_sum fun y _ => by split <;> simp [r.nonneg]

theorem compatibleMass_self (r : HistoryLaw Z) {R : Z → Z → Prop}
    (h : ∀ x, R x x) (x : Z) : r.mass x ≤ compatibleMass r R x := by
  unfold compatibleMass
  have he : r.mass x = (if R x x then r.mass x else 0) := (ite_eq_left (h x)).symm
  exact he.trans_le (single_le_sum (f:=fun y => if R x y then r.mass y else 0)
    (fun y _ => by split <;> simp [r.nonneg]) (mem_univ x))

theorem historyPhi_le_one (r : HistoryLaw Z) (R : Z → Z → Prop)
    {θ : ℝ} (hθ : 0 ≤ θ) : historyPhi r R θ ≤ 1 := by
  refine le_trans ?_ r.total.le
  apply sum_le_sum
  intro x _
  obtain ⟨lo,hi⟩ := compatibleMass_unit r R x
  exact mul_le_of_le_one_right (r.nonneg _) (Real.rpow_le_one lo hi hθ)

/-- For t = -θ log p, use exp(-t) ≤ 1 / (1+t). -/
theorem phi_scalar_slope {p θ ε : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hθ : 0 ≤ θ)
    (he : θ * (-log p) ≤ ε) :
    p ^ θ ≤ 1 + θ * (1-ε) * log p := by
  let t := θ * (-log p)
  have ht : 0 ≤ t := mul_nonneg hθ (neg_nonneg.mpr (log_nonpos hp.le hu))
  have hl : 0 < t + 1 := by positivity
  have hb : exp (-t) ≤ 1 - (1-ε)*t := by
    rw [exp_neg]
    refine le_trans ((inv_le_inv₀ (exp_pos t) hl).mpr (add_one_le_exp t)) ?_
    rw [← one_div, div_le_iff₀ hl]
    have e : 0 ≤ ε-t := sub_nonneg.mpr he
    have e' : 0 ≤ ε := ht.trans he
    nlinarith [mul_nonneg e ht,mul_nonneg e' (sq_nonneg t)]
  rw [rpow_def_of_pos hp]
  convert hb using 1 <;> unfold t <;> ring_nf

/-- A uniform bound for the information of every positive-mass class. -/
def historyLogBound (r : HistoryLaw Z) : ℝ := ∑ x, |log (r.mass x)|

theorem historyLogBound_nonneg (r : HistoryLaw Z) : 0 ≤ historyLogBound r :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem historyPhi_slope (r : HistoryLaw Z) {R : Z → Z → Prop} (hr : ∀ x, R x x)
    {θ ε : ℝ} (hθ : 0 ≤ θ) (hs : θ * historyLogBound r ≤ ε) :
    historyPhi r R θ ≤ 1 - θ*(1-ε)*partitionEntropy r.mass R := by
  have main : historyPhi r R θ ≤
      ∑ x, r.mass x * (1 + θ*(1-ε)*log (compatibleMass r R x)) := by
    apply sum_le_sum
    intro x _
    rcases (r.nonneg x).eq_or_lt with h|h
    · simp [← h]
    have hm := compatibleMass_self r hr x
    refine mul_le_mul_of_nonneg_left
      (phi_scalar_slope (h.trans_le hm) (compatibleMass_unit r R x).2 hθ ?_) h.le
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ) hs
    exact (neg_le_neg (log_le_log h hm)).trans
      ((neg_le_abs (log (r.mass x))).trans (single_le_sum
        (f:=fun z => |log (r.mass z)|) (fun _ _ => abs_nonneg _) (mem_univ x)))
  refine main.trans_eq ?_
  unfold partitionEntropy
  simp only [mul_add,mul_one,sum_add_distrib,r.total,mul_neg,sub_neg_eq_add,mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _


/-- One explicit positive interval works for all relations on all the
laws. The alphabets need not coincide. The bound includes θ = 0 too. -/
theorem historyPhi_uniform {I : Type*} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (laws : ∀ i, HistoryLaw (X i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ δ →
      ∀ (i : I) (R : X i → X i → Prop), Equivalence R →
        historyPhi (laws i) R θ ≤ 1 - θ*(1-ε)*partitionEntropy (laws i).mass R := by
  let L := ∑ i, historyLogBound (laws i)
  have hL : 0 ≤ L := sum_nonneg fun i _ => historyLogBound_nonneg _
  have hpos : 0 < 1 + L := by positivity
  refine ⟨min 1 (ε/(1+L)), lt_min zero_lt_one (div_pos hε hpos), min_le_left _ _,
    fun θ hθ hδ i R hr => ?_⟩
  apply historyPhi_slope _ hr.refl hθ
  have h : historyLogBound (laws i) ≤ L := single_le_sum
    (f:=fun j => historyLogBound (laws j)) (fun _ _ => historyLogBound_nonneg _) (mem_univ i)
  exact (mul_le_mul_of_nonneg_left (h.trans (by linarith : L ≤ 1 + L)) hθ).trans
    ((le_div_iff₀ hpos).mp (hδ.trans (min_le_right _ _)))

theorem historyPhi_eventually {I : Type*} [Fintype I] (laws : I → HistoryLaw Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ (i : I) (R : Z → Z → Prop), Equivalence R →
      historyPhi (laws i) R θ ≤ 1 - θ*(1-ε)*partitionEntropy (laws i).mass R := by
  obtain ⟨δ,hδ,_,bound⟩ := historyPhi_uniform (X:=fun _ : I => Z) laws hε
  filter_upwards [Ioc_mem_nhdsGT hδ] with θ hθ
  exact bound θ hθ.1.le hθ.2


/-- The tangent inequality in the opposite direction has no smallness
restriction. In particular a zero-entropy test costs exactly one. -/
theorem historyPhi_tangent (r : HistoryLaw Z) {R : Z → Z → Prop} (hr : ∀ x, R x x)
    (θ : ℝ) : 1 - θ * partitionEntropy r.mass R ≤ historyPhi r R θ := by
  have h : (∑ x, r.mass x * (log (compatibleMass r R x) * θ + 1)) ≤
      historyPhi r R θ := by
    apply sum_le_sum
    intro x _
    rcases (r.nonneg x).eq_or_lt with h|h
    · simp [← h]
    apply mul_le_mul_of_nonneg_left _ h.le
    rw [rpow_def_of_pos (h.trans_le (compatibleMass_self r hr x))]
    exact add_one_le_exp _
  refine le_trans (le_of_eq ?_) h
  unfold partitionEntropy
  simp only [mul_add,mul_one,sum_add_distrib,r.total,mul_neg,sub_neg_eq_add,mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  change θ * (r.mass x * log (compatibleMass r R x)) = _
  ring

theorem historyPhi_zero_entropy (r : HistoryLaw Z) {R : Z → Z → Prop}
    (hr : Equivalence R) (hz : partitionEntropy r.mass R = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    historyPhi r R θ = 1 := by
  refine le_antisymm (historyPhi_le_one _ _ hθ) ?_
  simpa [hz] using historyPhi_tangent r hr.refl θ

/-- Directly bounds the exponential sum in gridHistories_of_exponent.
The single cutoff works even when the sample set, labels, relations and
prices vary. Only the list of possible cell laws is fixed. -/
theorem historyPhi_family_exponent {I : Type*} [Fintype I] (laws : I → HistoryLaw Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ δ →
    ∀ {H : Type} [Fintype H] (S : Finset ℕ) (r : ℕ → HistoryLaw Z),
      (∀ n ∈ S, ∃ i, (r n).mass = (laws i).mass) →
    ∀ (q : H → ℝ), (∀ u, 0 ≤ q u) →
    ∀ (R : H → ℕ → Z → Z → Prop), (∀ u n, n ∈ S → Equivalence (R u n)) →
      (∑ u, (q u)^θ * exp (∑ n ∈ S, (historyPhi (r n) (R u n) θ - 1) / n)) ≤
      (∑ u, (q u)^θ * exp (-(θ*(1-ε)) *
        ∑ n ∈ S, partitionEntropy (r n).mass (R u n) / n)) := by
  obtain ⟨δ,hδ,hu,small⟩ := historyPhi_uniform (X:=fun _ : I => Z) laws hε
  refine ⟨δ,hδ,hu,?_⟩
  intro θ hlo hhi H inst S r cells q hq R hr
  apply sum_le_sum
  intro u _
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (hq u) θ)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨i,hi⟩ := cells n hn
  have slope := small θ hlo hhi i (R u n) (hr u n hn)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold historyPhi compatibleMass
  rw [hi]
  unfold historyPhi compatibleMass at slope
  linarith

end
end Rigidity
