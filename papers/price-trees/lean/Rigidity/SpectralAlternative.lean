import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Port of formal/Frontier/Alternative.lean (namespace adapted).
Strict test vectors versus nonzero subsolutions on a finite positive cone. -/
namespace Rigidity
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def StrictTest (B : (ι → ℝ) → ι → ℝ) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i, B c i < c i

def Expands (B : (ι → ℝ) → ι → ℝ) : Prop :=
  ∃ x : ι → ℝ, 0 ≤ x ∧ (∃ i, 0 < x i) ∧ x ≤ B x

/-- Existence requires no homogeneity or irreducibility. -/
theorem test_or_expands (B : (ι → ℝ) → ι → ℝ) (hc : Continuous B)
    (hm : Monotone B) (h0 : 0 ≤ B 0) : StrictTest B ∨ Expands B := by
  classical
  by_cases he : Expands B
  · exact Or.inr he
  left
  let cube := Set.Icc (0 : ι → ℝ) 1
  let face := cube ∩ ⋃ i : ι, {x : ι → ℝ | 1 ≤ x i}
  have compact : IsCompact face := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply i))
  have nonempty : face.Nonempty := by
    refine ⟨1, ⟨fun i => zero_le_one, le_rfl⟩, ?_⟩
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by change (1 : ℝ) ≤ 1; exact le_rfl⟩
  let loss (x : ι → ℝ) := ∑ i, max (x i - B x i) 0
  have cont : Continuous loss := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub ((continuous_apply i).comp hc)).max continuous_const
  obtain ⟨u, hu, hmin⟩ := compact.exists_isMinOn nonempty cont.continuousOn
  have pos : 0 < loss u := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu.2
    change 1 ≤ u i at hi
    have : ¬ u ≤ B u := fun h => he ⟨u, hu.1.1, ⟨i, lt_of_lt_of_le zero_lt_one hi⟩, h⟩
    rw [Pi.le_def, not_forall] at this
    obtain ⟨j,hj⟩ := this
    exact sum_pos' (fun i _ => le_max_right _ _) ⟨j, mem_univ j,
      lt_of_lt_of_le (sub_pos.mpr (lt_of_not_ge hj)) (le_max_left _ _)⟩
  let N : ℝ := Fintype.card ι
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let ε := loss u / N / 2
  have hp : 0 < ε := half_pos (div_pos pos hn)
  have heq : N * ε = loss u / 2 := by
    dsimp [ε]
    rw [← mul_div_assoc, mul_div_cancel₀ _ hn.ne']
  let K := cube ∩ ⋂ i : ι, {x : ι → ℝ | x i ≤ B x i + ε}
  have ck : IsCompact K := isCompact_Icc.inter_right
    (isClosed_iInter fun i => isClosed_le (continuous_apply i)
      (((continuous_apply i).comp hc).add continuous_const))
  have nk : K.Nonempty := by
    refine ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩, Set.mem_iInter.mpr fun i => ?_⟩
    exact le_trans (h0 i) (le_add_of_nonneg_right hp.le)
  obtain ⟨x, hx, hm₁⟩ := ck.exists_isMaxOn nk
    (continuous_finsetSum univ (fun i _ => continuous_apply i)).continuousOn
  have bound : ∀ i, x i ≤ B x i + ε := fun i => Set.mem_iInter.mp hx.2 i
  have inside : ∀ i, x i < 1 := by
    intro i
    by_contra! hi
    have hface : x ∈ face := ⟨hx.1, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
    have hle : loss u ≤ loss x := hmin hface
    have hsum : loss x ≤ ∑ _i : ι, ε := sum_le_sum fun j _ =>
      max_le (by linarith [bound j]) hp.le
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    change loss x ≤ N * ε at hsum
    linarith
  let y : ι → ℝ := fun i => min 1 (B x i + ε)
  have hxy : x ≤ y := fun i => le_min (inside i).le (bound i)
  have hy : y ∈ K := by
    refine ⟨⟨le_trans hx.1.1 hxy, fun i => min_le_left _ _⟩,
      Set.mem_iInter.mpr fun i => ?_⟩
    exact le_trans (min_le_right _ _) (add_le_add_left (hm hxy i) _)
  have lower : ∀ i, B x i < x i := by
    intro i
    by_contra! h
    have more : (∑ j, x j) < ∑ j, y j :=
      sum_lt_sum (fun j _ => hxy j)
        ⟨i, mem_univ i, lt_min (inside i) (by linarith)⟩
    exact (not_lt_of_ge (hm₁ hy)) more
  exact ⟨x, fun i => lt_of_le_of_lt (le_trans (h0 i) (hm hx.1.1 i)) (lower i), lower⟩

/-- For degree-one maps the certificates are mutually exclusive. -/
theorem test_iff_not_expands (B : (ι → ℝ) → ι → ℝ) (hc : Continuous B)
    (hm : Monotone B) (h0 : 0 ≤ B 0)
    (hs : ∀ (r : ℝ), 0 < r → ∀ c : ι → ℝ, B (r • c) = r • B c) :
    StrictTest B ↔ ¬ Expands B := by
  constructor
  · rintro ⟨c, cp, hlt⟩ ⟨x, _, ⟨j, hj⟩, hx⟩
    obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun a => x a / c a) univ_nonempty
    let r := x i / c i
    have hr : 0 < r := lt_of_lt_of_le (div_pos hj (cp j)) (hi j (mem_univ j))
    have bound : x ≤ r • c := fun a =>
      (div_le_iff₀ (cp a)).mp (hi a (mem_univ a))
    have h := hm bound i
    rw [hs r hr, Pi.smul_apply, smul_eq_mul] at h
    have hs₁ : r * c i = x i := div_mul_cancel₀ _ (cp i).ne'
    exact (lt_irrefl (x i)) (calc
      x i ≤ B x i := hx i
      _ ≤ r * B c i := h
      _ < r * c i := mul_lt_mul_of_pos_left (hlt i) hr
      _ = x i := hs₁)
  · exact fun h => (test_or_expands B hc hm h0).resolve_right h

variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Independent row choices. Coincident children correspond to added weights. -/
def bellman (w : (i : ι) → A i → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  univ.sup' univ_nonempty fun a : A i => ∑ j, w i a j * x j

/-- Exact alternative at level one. An expanding policy may have zero
coordinates in its witness, while the strict test has none. -/
theorem row_alternative (w : (i : ι) → A i → ι → ℝ)
    (hw : ∀ i a j, 0 ≤ w i a j) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i a, (∑ j, w i a j * c j) < c i) ↔
    ¬ ∃ (π : ∀ i, A i) (x : ι → ℝ), 0 ≤ x ∧ (∃ i, 0 < x i) ∧
        ∀ i, x i ≤ ∑ j, w i (π i) j * x j := by
  classical
  have hc : Continuous (bellman w) := continuous_pi fun i =>
    Continuous.finset_sup'_apply (f := fun a (x : ι → ℝ) => ∑ j, w i a j * x j) univ_nonempty
      fun a _ => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hm : Monotone (bellman w) := by
    intro x y h i
    apply sup'_le
    intro a ha
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw i a j))).trans
      (le_sup' (fun a => ∑ j, w i a j * y j) ha)
  have h0 : 0 ≤ bellman w 0 := by
    intro i
    simp [bellman]
  have hs : ∀ r : ℝ, 0 < r → ∀ c : ι → ℝ, bellman w (r • c) = r • bellman w c := by
    intro r hr c
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    have lin : ∀ a, (∑ j, w i a j * (r • c) j) = r * ∑ j, w i a j * c j := by
      intro a
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    unfold bellman
    apply le_antisymm
    · apply sup'_le
      intro a ha
      rw [lin]
      exact mul_le_mul_of_nonneg_left (le_sup' (fun a => ∑ j, w i a j * c j) ha) hr.le
    · obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun a => ∑ j, w i a j * c j)
      rw [eq, ← lin]
      exact le_sup' (fun a => ∑ j, w i a j * (r • c) j) ha
  have spec : StrictTest (bellman w) ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i a, (∑ j, w i a j * c j) < c i := by
    simp [StrictTest, bellman, sup'_lt_iff]
  rw [← spec, test_iff_not_expands _ hc hm h0 hs]
  apply not_congr
  constructor
  · rintro ⟨x, hx, hx', h⟩
    have row : ∀ i, ∃ a, x i ≤ ∑ j, w i a j * x j := by
      intro i
      obtain ⟨a, _, ha⟩ := (le_sup'_iff univ_nonempty).mp
        (show x i ≤ univ.sup' univ_nonempty (fun a => ∑ j, w i a j * x j) from h i)
      exact ⟨a,ha⟩
    exact ⟨fun i => Classical.choose (row i), x, hx, hx', fun i => Classical.choose_spec (row i)⟩
  · rintro ⟨π,x,hx,hx',h⟩
    exact ⟨x,hx,hx', fun i => (h i).trans
      (le_sup' (fun a => ∑ j, w i a j * x j) (mem_univ (π i)))⟩

end
end Rigidity
