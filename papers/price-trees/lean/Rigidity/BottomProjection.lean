import Rigidity.BottomOrder
import Rigidity.Minimax

/-! The projected law really is supported on the row space at the new
time, and has the same conditional entropies on all retained slots. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {i j : Fin k} {A : SplitSet k}
  {q : BitColumn k → ℝ} {τ e : Equiv.Perm (Slot k)}

def bottomNet (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (q : BitColumn k → ℝ) (A : SplitSet k) : ℝ :=
  ∑ v ∈ A, p v * (retainedScore L τ q A v - 1)

theorem bottomNet_init {p : Prices k}
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p) :
    bottomNet L p τ q (initialSplits i) = netPressure L i.val p := by
  have he (v : Slot k) : retainedScore L τ q (initialSplits i) v = splitGradient L i.val τ q v := by
    simp [retainedScore,splitGradient,initialSplits,splitLater]
    rfl
  unfold bottomNet netPressure
  simp_rw [he]
  rw [← hm,priceEval,← sum_sub_distrib,initialSplits,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v.val < i.val
  · simp [h,mul_sub]
  simp [h,splitGradient]

private theorem letter_move (hc : canonicalRows L) (ha : legalSplits L i A)
    (v : Slot k) (x : BitColumn k) :
    splitLetter (bottomRows L e) (e v) (retainedBits L A x) =
      if v ∈ A then splitLetter L v x else 0 := by
  rw [← retainedBits_eq hc ha]
  simp [bottomRows,splitLetter]

private theorem push_probability {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) {q : X → ℝ}
    (hq : q ∈ probVectors X) : finitePush f q ∈ probVectors Y :=
  ⟨fun _ => sum_nonneg fun x _ => hq.1 x,(sum_fiberwise univ f q).trans hq.2⟩

private theorem valid_move (hc : canonicalRows L) (ha : legalSplits L i A)
    (he : ∀ v, (e v).val < j.val ↔ v ∈ A) (hq : q ∈ probVectors (BitColumn k)) :
    finitePush (retainedBits L A) q ∈ splitLaws (bottomRows L e) j.val := by
  refine ⟨push_probability _ hq,fun x hx => ?_⟩
  unfold finitePush
  apply sum_eq_zero
  intro y hy
  exfalso
  apply hx
  simp only [mem_filter] at hy
  rw [← hy.2]
  intro v hv
  obtain ⟨u,rfl⟩ := e.surjective v
  have h := letter_move (e := e) hc ha u y
  rw [ite_eq_right (mt (he _).mpr (not_lt_of_ge hv))] at h
  exact (sub_eq_zero.mp h).symm

private theorem move_gradient (hc : canonicalRows L) (ha : legalSplits L i A)
    (he : ∀ v, (e v).val < j.val ↔ v ∈ A) (v : Slot k) :
    splitGradient (bottomRows L e) j.val (e.symm.trans τ)
      (finitePush (retainedBits L A) q) (e v) = retainedScore L τ q A v := by
  have h (u : Slot k) (hu : u ∈ A) (x : BitColumn k) :
      splitLetter (bottomRows L e) (e u) (retainedBits L A x) = splitLetter L u x := by
    rw [letter_move hc ha,ite_eq_left hu]
  have hh (x y) :
      splitLater (bottomRows L e) j.val (e.symm.trans τ) (e v)
          (retainedBits L A x) (retainedBits L A y) =
        keptHistory L τ A v x y := by
    apply propext
    constructor
    · intro H u hu hlt
      have h' := H (e u) ((he _).mpr hu) (by simpa using hlt)
      rwa [h u hu,h u hu] at h'
    intro H w hw hlt
    obtain ⟨u,rfl⟩ := e.surjective w
    have hu := (he u).mp hw
    rw [h u hu,h u hu]
    exact H u hu (by simpa using hlt)
  unfold splitGradient retainedScore
  dsimp only
  by_cases hv : v ∈ A
  · rw [ite_eq_left ((he v).mpr hv),ite_eq_left hv,partitionEntropy_push,partitionEntropy_push]
    simp only [hh,h v hv]
    rfl
  rw [ite_eq_right (mt (he v).mp hv),ite_eq_right hv]

theorem bottomNet_project (hc : canonicalRows L) (ha : legalSplits L i A)
    (he : ∀ v, (e v).val < j.val ↔ v ∈ A) (hq : q ∈ probVectors (BitColumn k))
    (p : Prices k) (τ : Equiv.Perm (Slot k)) :
    bottomNet L (p ∘ e) τ q A ≤ netPressure (bottomRows L e) j.val p := by
  have h := splitPressure_ge _ _ p (e.symm.trans τ) (valid_move hc ha he hq)
  let g := splitGradient (bottomRows L e) j.val (e.symm.trans τ)
    (finitePush (retainedBits L A) q)
  unfold netPressure
  apply le_trans _ (sub_le_sub h le_rfl)
  rw [← sum_sub_distrib,← Equiv.sum_comp e (fun u => p u * g u - if u.val < j.val then p u else 0)]
  unfold bottomNet
  conv_lhs =>
    arg 1
    rw [← show univ.filter (fun v => v ∈ A) = A by ext x; simp]
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  rw [show g (e v) = _ from move_gradient hc ha he v]
  by_cases hv : v ∈ A
  · simp [hv,he,mul_sub]
  simp [hv,he,retainedScore]

end
end Rigidity
