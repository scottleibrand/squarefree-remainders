import Rigidity.SharpInsertContract
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem sharp_log_third (x : ℝ) : log 3 + x/3 ≤ log (2 + exp x) := by
  have h := sharp_support (p:=1/3) (by norm_num) (by norm_num) x
  rw [sharpSlope,show (1:ℝ)/(2*(1/3)) = 3/2 by norm_num,show (1:ℝ)/(1-1/3) = 3/2 by norm_num,
    log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith

theorem sharp_G_bound {r l m a : ℝ} (hr : 0 < r) (h : m ≤ l-a) :
    exchG r l a ≤ r * (2 * log 2 - log 3) - m/3 := by
  have hh := mul_le_mul_of_nonneg_left (sharp_log_third (m/r)) hr.le
  rw [mul_add,←mul_div_assoc,mul_div_cancel₀ _ hr.ne'] at hh
  have hg := sharp_G_mono hr h
  unfold pressD at hg
  linarith

def sharpPath (L : SplitRows k) (p c : Prices k) (v : Slot k) :=
  let C := ∑ i ∈ insert v (exchAnc L v), c i
  C ≤ p v * (2 * log 2 - log 3) ∧
    ∀ u, directSplit L u v → C ≤ p v * (2 * log 2 - log 3) - (log 3 - log 2) * p u / 3

theorem sharp_path_step (hp : ∀ i, 0 < p i)
    (h : ∀ u, directSplit L u w → sharpPath L p c u) :
    sharpPath L p (exchUpdate L p w c) w := by
  have he (u) (hu : directSplit L u w) :
      exchG (p w) (exchL L p w) (∑ i ∈ exchAnc L w, c i) ≤
        p w * (2 * log 2 - log 3) - (log 3 - log 2) * p u / 3 := by
    apply sharp_G_bound (hp _)
    rw [sharp_parent hu,sharp_anc hu]
    linarith [(h u hu).1]
  simp only [sharpPath,sharp_update_path]
  refine ⟨?_,he⟩
  rcases Nat.eq_zero_or_pos w.val with hw|hw
  · have h := sharp_parent_zero (p:=p) (L:=L) hw
    rw [h.1,h.2,sum_empty]
    simpa using sharp_G_bound (r:=p w) (l:=0) (m:=0) (a:=0) (hp w) (by norm_num)
  obtain ⟨u,hu⟩ := lowerOrder_parent hw L
  exact (he u hu).trans (sub_le_self _ (by
    have := hp u
    have : 0 < log 3 - log 2 := by linarith [log_three_gt_d9,log_two_lt_d9]
    positivity))

theorem SharpTrack.path (h : SharpTrack L p τ A T c)
    (hp : ∀ i, 0 < p i) (hf : ∀ i j, splitAncestor L i j → p i ≤ p j)
    (ha : lowerIdeal L A) (ho : lowerOrder L τ) (hv : v ∈ A) (ht : v ∈ T) :
    sharpPath L p c v := by
  induction h generalizing v with
  | start => simp at ht
  | @skip w T c h hw ih =>
    exact ih hv ((mem_insert.mp ht).resolve_left fun e => hw (e ▸ hv))
  | @step w T c h hw hh hm he ih =>
    rcases mem_insert.mp ht with rfl|ht
    · exact sharp_path_step hp (fun u hu => ih (ha _ _ hu.1 hw) (he _ (ho _ _ hu.1)))
    have hh' : (∑ i ∈ insert v (exchAnc L v), exchUpdate L p w c i) ≤
        ∑ i ∈ insert v (exchAnc L v), c i := by
      refine sum_le_sum fun i hi => sharp_update_le hp hf (h.nonneg hp hf) (fun e => hm ?_)
      subst i
      rcases mem_insert.mp hi with rfl|hi
      · exact ht
      exact hh _ _ (ho _ _ (exchAnc_mem.mp hi)) ht
    exact ⟨hh'.trans (ih hv ht).1,fun u hu => hh'.trans ((ih hv ht).2 _ hu)⟩

theorem SharpFrame.path (f : SharpFrame L p τ A w c) (hd : directSplit L v w) :
    sharpPath L p c v := by
  have hv := (mem_insert.mp (f.join _ _ hd.1 (mem_insert_self _ _))).resolve_left hd.1.1.ne
  exact f.track.path f.pos f.weak f.ideal f.order hv (sharpBefore_mem.mpr (f.order _ _ hd.1))

theorem SharpFrame.adv_sum (f : SharpFrame L p τ A w c) (hd : directSplit L v w) :
    p v * log 2 - (∑ i ∈ insert v (exchAnc L v), c i) ≤ sharpAdv L p B c w x := by
  rw [sharpAdv,sharp_parent hd,sharp_anc hd]
  refine sub_le_sub_left (sum_le_sum fun i _ => ?_) _
  unfold exchBox
  split
  · exact le_rfl
  exact (f.track.nonneg f.pos f.weak) _

theorem SharpFrame.adv_lower (f : SharpFrame L p τ A w c) (hd : directSplit L v w) :
    (log 3 - log 2) * p v ≤ sharpAdv L p B c w x := by
  refine le_trans ?_ (f.adv_sum hd)
  linarith [(f.path hd).1]

theorem SharpFrame.adv_B (f : SharpFrame L p τ A w c) (hu : directSplit L u v)
    (hd : directSplit L v w) :
    (log 3 - log 2) * p v + (log 3 - log 2) * p u / 3 ≤ sharpAdv L p B c w x := by
  refine le_trans ?_ (f.adv_sum hd)
  linarith [(f.path hd).2 _ hu]

end
end Rigidity
