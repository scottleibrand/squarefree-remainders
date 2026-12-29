import Rigidity.ForkTilt

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem fork_optimality (hr : rootAttainment k) {n : ℕ} {L : SplitRows k} {p : Prices k} {C : PressCuts p}
    (hc : canonicalRows L) (_hn : n ≤ k-1) (hp : p ∈ conePrices L) (hpos : ∀ i, 0 < p i)
    (hl : pressLocalUpper k) (a : Finset (Slot k) → ℝ → BitColumn k → ℝ) (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)) ∧
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))) := by
  constructor
  · intro i hi t ht hv
    obtain ⟨ν,hν,e⟩ := splice_attain hr hc C hp (hpos i) hi
      (legal (pressChild L i false) (p i)) (legal (pressChild L i true) (p i)) t
    exact e.ge.trans (best _ (fork_piece L i) t (fork_floor hp ht hv) ν hν)
  intro i hi t ht hv
  let U := pressBranch L i
  let A := pressChild L i false
  let B := pressChild L i true
  let z := pressReward t / p i
  let q := a U t
  have hq : q ∈ splitLaws L n := legal U t
  have hu := best _ (fork_piece L i) t (fork_floor hp ht hv)
  obtain ⟨ν,hν,e⟩ := fork_reroll hr hc C hp (hpos i) hi hq t
  have he := hu ν hν
  rw [e,fork_objective C hp (hpos i)] at he
  have hx : forkCap L i q z ≤ forkLocal L i q z :=
    le_of_mul_le_mul_left (le_of_add_le_add_left he) (hpos i)
  have hy := fork_tangent hc hl hq.1 hx
  have hlq : forkLocal L i q z ≤ forkCap L i q z := hl L hc q hq.1 i z
  have h₁ : C.objective L U t q ≤
      C.objective L A (p i) q + C.objective L B (p i) q -
        p i * pressD z * pressZero L (pressDesc L i) q := by
    rw [show U = pressBranch L i from rfl, fork_objective C hp (hpos i)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hlq (hpos i).le) _).trans
      (forkBound C L i hq.1 z)
  obtain ⟨m,hm,em⟩ := splice_attain hr hc C hp (hpos i) hi (legal A (p i)) (legal B (p i)) t
  have h₂ := em.ge.trans ((hu m hm).trans h₁)
  have h₃ := best _ (pressPiece_child L i false) _ (pressChild_floor hp i false) q hq
  have h₄ := best _ (pressPiece_child L i true) _ (pressChild_floor hp i true) q hq
  have pos : 0 < p i * pressD z := by
    have he : z ≤ 1/2 := by unfold z; linarith [(pressZ_ratio (hpos i) ht hv).2,Real.log_two_lt_d9]
    exact mul_pos (hpos i) (lt_of_lt_of_le (by norm_num) (pressD_lower he))
  change pressZero L (pressBranch L i) q ≤
    pressR z * pressZero L A (a A (p i)) * pressZero L B (a B (p i))
  rw [hy,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold pressR; positivity)
  apply le_of_mul_le_mul_left _ pos
  unfold A B z at *
  linarith only [h₂,h₃,h₄]

end
end Rigidity
