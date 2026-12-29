import Rigidity.SharpInsertTrack
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


def sharpGain (r m : ℝ) := r * (log (2 + exp (m/r)) - 1) - m

def sharpAdv (L : SplitRows k) (p : Prices k) (B : SplitSet k) (c : Prices k)
    (w : Slot k) (x : BitColumn k) :=
  exchL L p w - ∑ i ∈ exchAnc L w, exchBox L B c x i

theorem sharp_boxes (h : ∀ i ∈ B, ¬ splitAncestor L w i) (hw : w ∉ B) (hz : c w = 0) :
    (∑ i, exchBox L B (exchUpdate L p w c) x i) - (∑ i, exchBox L B c x i) =
    p w * pressD (sharpAdv L p B c w x / p w) - ∑ i ∈ exchAnc L w, exchBox L B c x i := by
  have he := exchBox_after (L:=L) (B:=B) (x:=x) (v:=w) (p:=p) (c:=c)
  have hf : exchBoth L B w x := exchBoth_iff.mpr fun i hi hh => (h i hi hh).elim
  rw [erase_eq_of_notMem hw,ite_eq_left hf,exchTilt,exchStack,erase_eq_of_notMem hw] at he
  have hc : (∑ i ∈ insert w (exchAnc L w), exchBox L B c x i) =
      ∑ i ∈ exchAnc L w, exchBox L B c x i := by
    rw [sum_insert exchAnc_irrefl]
    simp [exchBox,hz]
  rw [sharpAdv,←he,←hc,←sum_sub_distrib,←sum_sub_distrib]
  symm
  refine sum_subset (subset_univ _) fun i _ hi => sub_eq_zero.mpr ?_
  have hi' : i ≠ w ∧ i ∉ exchAnc L w := by simpa only [mem_insert,not_or] using hi
  simp only [exchBox,exchUpdate,exchRun,exchNext,hi'.2,hi'.1,↓reduceIte]

theorem sharp_pot (ha : lowerIdeal L A) (hs : B ⊆ A) (hw : w ∉ A) (hz : c w = 0) :
    exchPot L p (insert w A) B (exchUpdate L p w c) x =
      exchPot L p A B c x + sharpGain (p w) (sharpAdv L p B c w x) + p w := by
  have h (i) (hi : i ∈ B) : ¬ splitAncestor L w i := fun e => hw (ha _ _ e (hs hi))
  have he := sharp_boxes (x:=x) (p:=p) h (mt (@hs w) hw) hz
  have hd : insert w A \ B = insert w (A \ B) := by
    have := mt (@hs w) hw
    ext i; simp only [mem_insert,mem_sdiff]; grind
  have hn : w ∉ A \ B := fun e => hw (mem_sdiff.mp e).1
  have hf : (∑ i ∈ B, exchLost L p B x w i) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right fun e => h _ hi e.1.1
  rw [exchPot,exchPot,exchFront,exchFront,hd,sum_insert hn,sum_insert hn,hf,zero_add,
    exchBase,sharpGain]
  unfold sharpAdv pressD at *
  linear_combination -he

def sharpOld (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k)) (A B : SplitSet k)
    (c : Prices k) (μ : BitColumn k → ℝ) :=
  exchSubValue L p τ A B c μ - ∑ i ∈ A, p i

def sharpNew (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k)) (A B : SplitSet k)
    (c : Prices k) (w : Slot k) (μ : BitColumn k → ℝ) :=
  sharpOld L p τ A B c μ + ∑ x, μ x * sharpGain (p w) (sharpAdv L p B c w x)

variable {μ : BitColumn k → ℝ}

theorem sharp_sub (ha : lowerIdeal L A) (hs : B ⊆ A) (hw : w ∉ A) (hz : c w = 0)
    (hμ : μ ∈ probVectors (BitColumn k)) :
    exchSubValue L p τ (insert w A) B (exchUpdate L p w c) μ - (∑ i ∈ insert w A, p i) =
      sharpNew L p τ A B c w μ := by
  simp only [sharpNew,sharpOld,exchSubValue,sharp_pot ha hs hw hz,sum_insert hw,
    mul_add,sum_add_distrib,←sum_mul,hμ.2,one_mul]
  ring

theorem sharp_old_congr (ha : lowerIdeal L A) (hs : B ⊆ A) (he : ∀ i ∈ A, p i = q i) :
    sharpOld L p τ A B c μ = sharpOld L q τ A B c μ := by
  have hh : ∀ i ∈ A, exchL L p i = exchL L q i := fun i hi =>
    sharp_parent_congr (fun j hj => he _ (ha _ _ hj hi))
  have he' : ∀ x, exchPot L p A B c x = exchPot L q A B c x := by
    intro x
    rw [exchPot,exchPot,exchFront,exchFront]
    refine congrArg (· - _) (congrArg₂ (· - ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
    · exact fun i hi => by rw [exchBase,exchBase,he _ (mem_sdiff.mp hi).1,hh _ (mem_sdiff.mp hi).1]
    exact fun i hi => sum_congr rfl fun j _ => by rw [exchLost,exchLost,he _ (mem_sdiff.mp hi).1]
  simp only [sharpOld,exchSubValue,he',exchEval_restrict]
  exact congrArg₂ (· - ·) (congrArg (· + _)
    (sum_congr rfl fun i hi => by rw [he _ (hs hi)])) (sum_congr rfl he)

end
end Rigidity
