import Rigidity.SharpTiedPolicy

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real
variable {L : SplitRows k} {p : Prices k} {C : PressCuts p} {a b : BitColumn k → ℝ}

theorem tied_fork_score (C : PressCuts p) (hp : p ∈ tiedCone L) (i : Slot k)
    (a : BitColumn k → ℝ) :
    C.score L (pressBranch L i) a = C.score L (pressDesc L i) a + p i *
      (partitionEntropy a (pressLetters L (pressBranch L i)) -
        partitionEntropy a (pressLetters L (pressDesc L i))) := by
  have h := fun j => tiedDelta_weighted L ⊤ a i C hp j
  have ht := fun S => pressEntropy_letters L (V := ⊤) (μ := a) S (fun _ _ => Submodule.mem_top)
  simp only [pressDelta,pressIncrement,ht] at h
  rw [add_comm,← sub_eq_iff_eq_add]
  simp only [PressCuts.score,pressBranch,← sum_sub_distrib,← mul_sub,h,← sum_mul,C.recover]


end
end Rigidity

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real
variable {L : SplitRows k} {p : Prices k} {C : PressCuts p} {a b : BitColumn k → ℝ}
  {i : Slot k} {n : ℕ}

theorem tied_fork_objective (C : PressCuts p) (hp : p ∈ tiedCone L) (hi : 0 < p i)
    (a : BitColumn k → ℝ) (t : ℝ) :
    C.objective L (pressBranch L i) t a =
      C.score L (pressDesc L i) a + p i * forkLocal L i a (pressReward t / p i) := by
  rw [PressCuts.objective,tied_fork_score C hp,forkLocal,mul_add,← mul_assoc (p i) (_ / _),
    mul_div_cancel₀ _ hi.ne']
  ring

theorem tied_fork_reroll (hr : rootAttainment k) (hc : canonicalRows L)
    (C : PressCuts p) (hp : p ∈ tiedCone L) (hi : 0 < p i)
    (hn : i.val < n) (ha : a ∈ splitLaws L n) (t : ℝ) :
    ∃ ν ∈ splitLaws L n, C.objective L (pressBranch L i) t ν =
      C.score L (pressDesc L i) a + p i * forkCap L i a (pressReward t / p i) := by
  obtain ⟨ν,hν,he,h⟩ := hr L hc n i hn a ha (pressReward t / p i)
  refine ⟨ν,hν,?_⟩
  have hs : C.score L (pressDesc L i) ν = C.score L (pressDesc L i) a :=
    sum_congr rfl fun _ _ => congrArg (_ * ·) (he _ inter_subset_right)
  rw [tied_fork_objective C hp hi,hs,forkLocal,he _ Subset.rfl,h]
  rfl

theorem tied_fork_floor (hp : p ∈ tiedCone L) {t : ℝ} (ht : 0 ≤ t) (h : t < p i) :
    tiedFloor p (pressBranch L i) t := by
  refine ⟨ht,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|he
  · exact h
  linarith [hp.2 i j ((pressDesc_iff ..).mp he)]

theorem tied_splice_attain (hr : rootAttainment k) (hc : canonicalRows L)
    (C : PressCuts p) (hp : p ∈ tiedCone L) (hi : 0 < p i)
    (hn : i.val < n) (ha : a ∈ splitLaws L n) (hb : b ∈ splitLaws L n) (t : ℝ) :
    ∃ ν ∈ splitLaws L n, C.objective L (pressBranch L i) t ν =
      C.objective L (pressChild L i false) (p i) a +
      C.objective L (pressChild L i true) (p i) b -
      p i * pressD (pressReward t / p i) *
        pressZero L (pressChild L i false) a * pressZero L (pressChild L i true) b := by
  obtain ⟨ν,hν,e⟩ := tied_fork_reroll hr hc C hp hi hn (splice_valid hn ha hb) t
  obtain ⟨hl,hb',hd⟩ := splice_status L i ha.1 hb.1
  refine ⟨ν,hν,?_⟩
  rw [e,splice_score C L i ha.1 hb.1,forkCap,hl,hb',hd]
  unfold PressCuts.objective pressReward
  ring

end
end Rigidity

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem tied_fork_optimality (hr : rootAttainment k) {n : ℕ} {L : SplitRows k} {p : Prices k} {C : PressCuts p}
    (hc : canonicalRows L) (_hn : n ≤ k-1) (hp : p ∈ tiedCone L) (hpos : ∀ i, 0 < p i)
    (hl : pressLocalUpper k) (a : Finset (Slot k) → ℝ → BitColumn k → ℝ) (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)) ∧
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))) := by
  constructor
  · intro i hi t ht hv
    obtain ⟨ν,hν,e⟩ := tied_splice_attain hr hc C hp (hpos i) hi
      (legal (pressChild L i false) (p i)) (legal (pressChild L i true) (p i)) t
    exact e.ge.trans (best _ (fork_piece L i) t (tied_fork_floor hp ht hv) ν hν)
  intro i hi t ht hv
  let U := pressBranch L i
  let A := pressChild L i false
  let B := pressChild L i true
  let z := pressReward t / p i
  let q := a U t
  have hq : q ∈ splitLaws L n := legal U t
  have hu := best _ (fork_piece L i) t (tied_fork_floor hp ht hv)
  obtain ⟨ν,hν,e⟩ := tied_fork_reroll hr hc C hp (hpos i) hi hq t
  have he := hu ν hν
  rw [e,tied_fork_objective C hp (hpos i)] at he
  have hx : forkCap L i q z ≤ forkLocal L i q z :=
    le_of_mul_le_mul_left (le_of_add_le_add_left he) (hpos i)
  have hy := fork_tangent hc hl hq.1 hx
  have hlq : forkLocal L i q z ≤ forkCap L i q z := hl L hc q hq.1 i z
  have h₁ : C.objective L U t q ≤
      C.objective L A (p i) q + C.objective L B (p i) q -
        p i * pressD z * pressZero L (pressDesc L i) q := by
    rw [show U = pressBranch L i from rfl, tied_fork_objective C hp (hpos i)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hlq (hpos i).le) _).trans
      (forkBound C L i hq.1 z)
  obtain ⟨m,hm,em⟩ := tied_splice_attain hr hc C hp (hpos i) hi (legal A (p i)) (legal B (p i)) t
  have h₂ := em.ge.trans ((hu m hm).trans h₁)
  have h₃ := best _ (pressPiece_child L i false) _ (tiedChild_floor hp i false) q hq
  have h₄ := best _ (pressPiece_child L i true) _ (tiedChild_floor hp i true) q hq
  have pos : 0 < p i * pressD z := by
    have he : z < Real.log 2 := by
      rw [show z = Real.log 2 * t / p i from rfl,div_lt_iff₀ (hpos i)]
      exact mul_lt_mul_of_pos_left hv (Real.log_pos (by norm_num))
    have hd : Real.exp z < 2 := by simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_lt_exp.mpr he
    refine mul_pos (hpos i) (sub_pos.mpr ?_)
    rw [show 2*Real.log 2 = Real.log (2*2) by rw [Real.log_mul (by norm_num) (by norm_num)]; ring]
    exact Real.log_lt_log (by positivity) (by linarith)
  change pressZero L (pressBranch L i) q ≤
    pressR z * pressZero L A (a A (p i)) * pressZero L B (a B (p i))
  rw [hy,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold pressR; positivity)
  apply le_of_mul_le_mul_left _ pos
  unfold A B z at *
  linarith only [h₂,h₃,h₄]

end
end Rigidity

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem tiedOpt_fork {n : ℕ} {L : SplitRows k} {p : Prices k} {C : PressCuts p}
    (hc : canonicalRows L) (hn : n ≤ k-1) (hp : p ∈ tiedCone L) (hpos : ∀ i, 0 < p i)
    (hl : pressLocalUpper k) (a : Finset (Slot k) → ℝ → BitColumn k → ℝ) (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)) ∧
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))) :=
  tied_fork_optimality (root_attainment k) hc hn hp hpos hl a legal best

end
end Rigidity
