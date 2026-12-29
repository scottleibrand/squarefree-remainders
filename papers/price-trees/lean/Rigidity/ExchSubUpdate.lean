import Rigidity.ExchSubSeg

/-! A split inserts a new loss at its own vertex and replaces the cumulative
loss on each ancestral suffix by a single log-sum-exp difference. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}

def exchG (r l x : ℝ) := r * pressD ((l-x)/r)

def exchNext (r l : ℝ) (v : Slot k) (Q : SplitSet k) (c : Prices k) : Prices k :=
  fun i => if i ∈ Q then
      exchG r l (exchCost c Q i.val k) - exchG r l (exchCost c Q (i.val+1) k)
    else if i = v then exchG r l 0 else c i

def exchR (r l : ℝ) (Q : SplitSet k) (c : Prices k) (b : ℕ) :=
  pressR ((l - exchCost c Q b k) / r)

def exchMeet (P Q : SplitSet k) (t : ℕ) : Prop :=
  t ≤ k ∧ (∀ i : Slot k, i.val < t → (i ∈ P ↔ i ∈ Q)) ∧
    ∀ i ∈ P, i ∈ Q → i.val < t

theorem exchMeet.symm (h : exchMeet P Q t) : exchMeet Q P t :=
  ⟨h.1,fun _ hi => (h.2.1 _ hi).symm,fun _ hi hj => h.2.2 _ hj hi⟩

theorem exchG_nonneg (hr : 0 < r) (hl : l ≤ r*log 2) :
    0 ≤ exchG r l 0 := by
  have h : (l-0)/r ≤ log 2 := (div_le_iff₀ hr).mpr (by linarith)
  have h' : 2 + exp ((l-0)/r) ≤ 2*2 := by
    have hh := exp_le_exp.mpr h
    rw [exp_log (by norm_num : (0:ℝ) < 2)] at hh
    linarith
  have g := log_le_log (by positivity) h'
  rw [log_mul (by norm_num) (by norm_num)] at g
  exact mul_nonneg hr.le (show 0 ≤ pressD ((l-0)/r) by unfold pressD; linarith)

theorem exchG_mono (hr : 0 < r) {x y : ℝ} (h : x ≤ y) : exchG r l x ≤ exchG r l y :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left
    (log_le_log (by positivity) (add_le_add le_rfl
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_left h _) hr.le)))) _) hr.le

theorem exchNext_nonneg (hr : 0 < r) (hl : l ≤ r*log 2) (hc : 0 ≤ c) :
    0 ≤ exchNext r l v Q c := by
  intro i
  change 0 ≤ _
  unfold exchNext
  split
  · apply sub_nonneg.mpr
    apply exchG_mono hr
    rw [exchCost_add (Nat.le_succ i.val) (exchSlot i)]
    exact le_add_of_nonneg_left (exchCost_nonneg hc)
  · split
    · exact exchG_nonneg hr hl
    · exact hc i

theorem exchR_nonneg : 0 ≤ exchR r l Q c b := by unfold exchR pressR; positivity

theorem exchR_le : exchR r l Q c b ≤ 1 := by
  unfold exchR pressR
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem exchCost_step (h : a ≤ b) :
    exchCost (exchNext r l v Q c) Q a b =
      exchG r l (exchCost c Q a k) - exchG r l (exchCost c Q b k) := by
  induction b, h using Nat.le_induction with
  | base => rw [exchCost_empty le_rfl,sub_self]
  | succ j hj ih =>
    rw [exchCost_add hj (Nat.le_succ _),ih]
    have seg : ∀ i, i ∈ exchSeg Q j (j+1) → i.val = j := by simp only [exchSeg_mem]; omega
    by_cases he : (exchSeg Q j (j+1)).Nonempty
    · obtain ⟨i,hi⟩ := he
      have eq := seg i hi
      have single : exchSeg Q j (j+1) = {i} := by
        ext u
        rw [mem_singleton]
        exact ⟨fun hu => Fin.ext ((seg u hu).trans eq.symm),fun hu => hu.symm ▸ hi⟩
      rw [exchCost.eq_def (exchNext r l v Q c),single,sum_singleton]
      simp only [exchNext, (exchSeg_mem.mp hi).1,↓reduceIte,eq]
      ring
    · have eq : exchCost c Q j k = exchCost c Q (j+1) k := by
        unfold exchCost
        congr 1
        ext u
        have h' : u ∉ exchSeg Q j (j+1) := fun hu => he ⟨_,hu⟩
        simp only [exchSeg_mem] at *
        grind
      rw [exchCost.eq_def (exchNext r l v Q c),not_nonempty_iff_eq_empty.mp he,sum_empty,eq,add_zero]

theorem exchStep_defect (hr : 0 < r) {s u : ℝ} :
    1 - exp (-(exchG r l (u+s) - exchG r l u)/r) =
      pressR ((l-u)/r) * (1-exp (-s/r)) := by
  unfold exchG pressD pressR
  have eq : -(r * (2*log 2 - log (2+exp ((l-(u+s))/r))) -
      r * (2*log 2 - log (2+exp ((l-u)/r))))/r =
      log (2+exp ((l-(u+s))/r)) - log (2+exp ((l-u)/r)) := by
    field_simp
    ring
  rw [eq,exp_sub,exp_log (by positivity),exp_log (by positivity),
    show (l-(u+s))/r = (l-u)/r + -s/r by ring,exp_add]
  field_simp
  ring

theorem exchD_step (hr : 0 < r) (hm : exchMeet P Q t) (hb : b ≤ t) :
    exchD r (exchNext r l v Q c) P a b =
      exchR r l Q c b * exchD r c P a b := by
  rcases le_total b a with h|h
  · rw [exchD_empty h,exchD_empty h,mul_zero]
  have same (d : Prices k) : exchCost d P a b = exchCost d Q a b :=
    exchCost_congr (fun i _ hi => hm.2.1 _ (hi.trans_le hb)) (fun _ _ _ _ => rfl)
  unfold exchD exchR
  rw [same,same c,exchCost_step h,exchCost_add h (hb.trans hm.1),add_comm (exchCost c Q a b)]
  exact exchStep_defect hr

theorem exchD_skip (hm : exchMeet P Q t) (ha : t ≤ a) (hv : v ∉ P) :
    exchD r (exchNext s l v Q c) P a b = exchD r c P a b := by
  apply exchD_congr (fun _ _ _ => Iff.rfl)
  intro i hi hai _
  unfold exchNext
  simp only [show i ∉ Q from fun h => (hm.2.2 i hi h).not_ge (ha.trans hai),
    show i ≠ v from fun h => hv (h ▸ hi), ↓reduceIte]

theorem exchD_part (hr : 0 < r) (hm : exchMeet P Q t)
    (ha : a ≤ t) (hb : t ≤ b) (hv : v ∉ P) :
    exchD r (exchNext r l v Q c) P a b =
      exchMix (exchR r l Q c t) (exchD r c P a b) (exchD r c P t b) := by
  rw [exchD_add ha hb,exchD_skip hm le_rfl hv,exchD_step hr hm le_rfl,exchD_add ha hb]
  unfold exchMix
  ring

end
end Rigidity
