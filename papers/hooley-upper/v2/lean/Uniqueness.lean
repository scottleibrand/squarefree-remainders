import Invariant

/-! A signed fixed point vanishing at the center vanishes identically.
The absolute-value equality propagates a zero first along the diagonal
and then from the diagonal to every other point in the unit square. -/
noncomputable section
open MeasureTheory Set
namespace Peaks

theorem center_unique {f : Pt → ℝ} (h : Board f) (w : action f = f)
    (hz : f (1/2,1/2) = 0) : ∀ z, f z = 0 := by
  have diag (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f (t,t) = 0 := by
    rcases lt_trichotomy t (1/2) with a|a|a
    · let p := (1/2-t)/(1-t)
      have ht1 : 0 < 1-t := by linarith
      have hp : p ∈ unit := ⟨div_pos (by linarith) ht1,(div_lt_one ht1).mpr (by linarith)⟩
      have e : (1/2-p)/(1-p) = t := by
        rw [div_eq_iff (sub_pos.mpr hp.2).ne']
        dsimp [p]; field_simp; ring
      have v := (propagate h w _ hz hp).2.1
      simpa only [pull_coord,mul_one,e] using v
    · rw [a]; exact hz
    · let p := 1-(1/2)/t
      have ht0 : 0 < t := by linarith
      have hp : p ∈ unit := ⟨sub_pos.mpr ((div_lt_one ht0).mpr a),
        sub_lt_self _ (div_pos (by norm_num) ht0)⟩
      have e : (1/2)/(1-p) = t := by
        rw [div_eq_iff (sub_pos.mpr hp.2).ne']
        dsimp [p]; field_simp; ring
      have v := (propagate h w _ hz hp).1
      simpa only [pull_coord,mul_zero,sub_zero,e] using v
  have go (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
      (a : x < y) : f (x,y) = 0 ∧ f (y,x) = 0 := by
    let d := 1+y-x
    let p := (y-x)/d
    let t := y/d
    have hd : 0 < d := by dsimp [d]; linarith
    have hp : p ∈ unit := ⟨div_pos (sub_pos.mpr a) hd,
      (div_lt_one hd).mpr (by dsimp [d]; linarith)⟩
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hy.1 hd.le,
      (div_le_one hd).mpr (by dsimp [d]; linarith [hx.2])⟩
    have ex : (t-p)/(1-p) = x := by
      rw [div_eq_iff (sub_pos.mpr hp.2).ne']
      dsimp [t,p]; field_simp; dsimp [d]; ring
    have ey : t/(1-p) = y := by
      rw [div_eq_iff (sub_pos.mpr hp.2).ne']
      dsimp [t,p]; field_simp; dsimp [d]; ring
    have v := (propagate h w _ (diag t ht) hp).2.2
    simpa only [pull_coord,mul_zero,mul_one,sub_zero,ex,ey] using v.symm
  rintro ⟨x,y⟩
  by_cases b : (x,y) ∈ square
  · rw [mem_square] at b
    rcases lt_trichotomy x y with a|a|a
    · exact (go x y b.1 b.2 a).1
    · subst y; exact diag x b.1
    · exact (go y x b.2 b.1 a).2
  exact h.off _ b

lemma roof_board : Board (fun z => roof 1 z.1 z.2) := by
  refine ⟨by unfold roof; fun_prop,fun z hz => roof_eq_zero ?_⟩
  rw [mem_square] at hz
  simp only [mem_Icc] at hz
  by_contra! h
  exact hz ⟨⟨h.1.le,h.2.2.1.le⟩,h.2.1.le,h.2.2.2.le⟩

lemma unique_multiple {f : ℝ → ℝ → ℝ} (hf : Board (fun z => f z.1 z.2))
    (he : fixed f) : ∀ x y, f x y = f (1/2) (1/2)/3 * roof 1 x y := by
  let c := f (1/2) (1/2)/3
  let d := fun z : Pt => f z.1 z.2 - c*roof 1 z.1 z.2
  have hd : Board d := by
    refine ⟨hf.ct.sub (continuous_const.mul roof_board.ct), ?_⟩
    intro z hz
    simp only [d,show f z.1 z.2 = 0 from hf.off z hz,
      show roof 1 z.1 z.2 = 0 from roof_board.off z hz,mul_zero,sub_zero]
  have w : action d = d := by
    dsimp only [d]
    rw [action_lin hf roof_board,action_fixed hf he,action_fixed roof_board roof_fixed]
  have u : d (1/2,1/2) = 0 := by
    norm_num [d,c,roof]
  intro x y
  exact sub_eq_zero.mp (center_unique hd w u (x,y))

#print axioms unique_multiple
end Peaks
