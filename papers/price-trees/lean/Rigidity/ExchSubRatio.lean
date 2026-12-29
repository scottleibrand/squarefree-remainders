import Rigidity.ExchSubUpdate

/-! A single marked split reduces all ancestral costs. The relative
reduction in a deficit is greater on a longer ancestral interval. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}

theorem exchRatio.mark (hr : 0 < r) (hc : 0 ≤ c) :
    exchRatio r P c (exchNext r l v P c) := by
  have h : ∀ a b, exchD r (exchNext r l v P c) P a b =
      exchR r l P c b * exchD r c P a b := by
    intro a b
    by_cases hb : b ≤ k
    · exact exchD_step hr ⟨le_rfl,fun _ _ => Iff.rfl,fun i _ _ => exchSlot i⟩ hb
    have eq (d : Prices k) : exchD r d P a b = exchD r d P a k := by
      have e : exchSeg P a b = exchSeg P a k := by
        ext i
        simp [exchSlot,(exchSlot i).trans_le (le_of_not_ge hb)]
      rw [exchD,exchD,exchCost,exchCost,e]
    have e : exchR r l P c b = exchR r l P c k := by
      simp [exchR,exchCost_empty (le_of_not_ge hb),exchCost_empty le_rfl]
    rw [eq,eq c,e]
    exact exchD_step hr ⟨le_rfl,fun _ _ => Iff.rfl,fun i _ _ => exchSlot i⟩ le_rfl
  constructor
  · intro a b
    rw [h]
    exact mul_le_of_le_one_left (exchD_nonneg hr hc) exchR_le
  · intro a i b _ _
    rw [h,h i]
    exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
theorem exchRatio.step (h : exchRatio r P c d) (hr : 0 < r) (hl : l ≤ r*log 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hm : exchMeet P Q t) (hv : v ∉ P)
    (he : exchR r l Q d t = exchR r l Q c t) :
    exchRatio r P (exchNext r l v Q c) (exchNext r l v Q d) := by
  constructor
  · intro a b
    by_cases hab : b ≤ a
    · simp only [exchD_empty hab,le_refl]
    have hab' := le_of_not_ge hab
    by_cases hta : t ≤ a
    · rw [exchD_skip hm hta hv,exchD_skip hm hta hv]
      exact h.1 _ _
    rcases le_total t b with htb|hbt
    · rw [exchD_part hr hm (le_of_not_ge hta) htb hv,
        exchD_part hr hm (le_of_not_ge hta) htb hv,he]
      exact exchMix_mono exchR_nonneg exchR_le (h.1 _ _) (h.1 _ _)
    have ef (u : Prices k) :=
      exchD_add (c := exchNext r l v Q u) (P := P) (r := r) hab' hbt
    have e0 := ef c
    have e1 := ef d
    rw [exchD_step hr hm le_rfl,exchD_step hr hm le_rfl] at e0
    rw [exchD_step hr hm le_rfl,exchD_step hr hm le_rfl,he] at e1
    exact exchMix_inner exchR_nonneg exchR_le
      (exchD_nonneg hr hc) exchD_lt (h.1 _ _) (exchD_nonneg hr hd)
      (exchD_le hr hc hab' hbt) (h.1 _ _) (h.2 _ _ _ hab' hbt)
      (exchD_nonneg hr (exchNext_nonneg hr hl hd)) e0 e1
  · intro a i b hai hib
    by_cases hbt : b ≤ t
    · simp only [exchD_step hr hm hbt]
      have nc : 0 ≤ exchR r l Q c b := exchR_nonneg
      have nd : 0 ≤ exchR r l Q d b := exchR_nonneg
      linear_combination (exchR r l Q c b * exchR r l Q d b) * h.2 a i b hai hib
    have htb := le_of_not_ge hbt
    by_cases hta : t ≤ a
    · simp only [exchD_skip hm hta hv,exchD_skip hm (hta.trans hai) hv]
      exact h.2 _ _ _ hai hib
    have hat := le_of_not_ge hta
    rw [exchD_part hr hm hat htb hv,exchD_part hr hm hat htb hv,he]
    rcases le_total t i with hti|hit
    · rw [exchD_skip hm hti hv,exchD_skip hm hti hv]
      have nr : 0 ≤ exchR r l Q c t := exchR_nonneg
      have mr : 0 ≤ 1 - exchR r l Q c t := sub_nonneg.mpr exchR_le
      unfold exchMix
      linear_combination (exchR r l Q c t) * h.2 a i b hai hib +
        (1-exchR r l Q c t) * h.2 t i b hti hib
    · rw [exchD_part hr hm hit htb hv,exchD_part hr hm hit htb hv,he]
      exact exchMix_cross exchR_nonneg exchR_le (h.2 _ _ _ hai hib) (h.2 _ _ _ hit htb)
        (exchD_nonneg hr hc) (exchD_le hr hc hit htb)
        (exchD_nonneg hr hd) (h.1 _ _) (exchD_le hr hc hai hib)

theorem exchDet.step (h : exchDet r P c d e f) (hr : 0 < r)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hd' : exchRatio r P c d) (he' : exchRatio r P c e)
    (hm : exchMeet P Q t) (hv : v ∉ P)
    (h1 : exchR r l Q d t = exchR r l Q c t)
    (h2 : exchR r l Q e t = exchR r l Q c t)
    (h3 : exchR r l Q f t = exchR r l Q c t) :
    exchDet r P (exchNext r l v Q c) (exchNext r l v Q d)
      (exchNext r l v Q e) (exchNext r l v Q f) := by
  intro a
  rcases le_total t a with hta|hat
  · simp only [exchD_skip hm hta hv]
    exact h a
  simp only [exchD_part hr hm hat hm.1 hv,h1,h2,h3]
  exact exchMix_det exchR_nonneg exchR_le (exchD_nonneg hr hc) (exchD_nonneg hr hc)
    (exchD_le hr hc hat hm.1) (exchD_nonneg hr hd) (hd'.1 _ _) (exchD_nonneg hr he)
    (he'.1 _ _) (exchD_nonneg hr hf) (h _) (h _)
    (hd'.2 _ _ _ hat hm.1) (he'.2 _ _ _ hat hm.1)

end
end Rigidity
