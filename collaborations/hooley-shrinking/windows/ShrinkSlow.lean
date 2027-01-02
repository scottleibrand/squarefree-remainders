import ShrinkCover

/-! Width selection and transfer. The upper estimate is needed only
at a thinner width than the one being tested. -/
noncomputable section
open Filter Topology CenterWindow
namespace Shrink

theorem transfer {c : ℝ} (hc : HasConstant c) {v w : ℝ → ℝ}
    (pv : ∀ᶠ x in atTop, 0 < v x) (pw : ∀ᶠ x in atTop, 0 < w x)
    (sv : Tendsto v atTop (𝓝 0)) (rel : Tendsto (fun x => w x / v x) atTop (𝓝 0))
    (upper : ∀ b > c, ∀ᶠ x in atTop, ratio x (w x) < b) :
    Tendsto (fun x => ratio x (v x)) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨floor_limit hc pv sv,?_⟩
  intro b hb
  obtain ⟨a,ha,ab⟩ := exists_between hb
  have lim : Tendsto (fun x => (1+w x/v x)^2*a) atTop (𝓝 a) := by
    simpa using (((rel.const_add 1).pow 2).mul_const a)
  filter_upwards [lim.eventually_lt_const ab,upper _ ha,pv,pw,eventually_gt_atTop 1]
    with x f h p r hx
  exact (compare hx p r).trans_lt
    ((mul_le_mul_of_nonneg_left h.le (sq_nonneg _)).trans_lt f)

private def scale (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private lemma decays : Tendsto scale atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold scale; simp only [one_div]; exact t.inv_tendsto_atTop

theorem select {c : ℝ} (hc : HasConstant c) :
    ∃ w : ℝ → ℝ, (∀ x, 0 < w x) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  classical
  have hp : ∀ j : ℕ, 0 < scale j := fun _ => by unfold scale; positivity
  have lim (j : ℕ) : Tendsto (fun x => ratio x (scale j)) atTop (𝓝 c) := by
    have he : (scale j)^2 * c / (scale j)^2 = c := mul_div_cancel_left₀ _ (pow_ne_zero _ (hp j).ne')
    have a := (hc _ (hp j)).div_const ((scale j)^2)
    rw [he] at a
    exact a
  choose A hA using fun j => eventually_atTop.1 ((lim j).eventually (Metric.ball_mem_nhds _ (hp j)))
  let f (x : ℝ) := Nat.findGreatest (fun j => A j ≤ x) ⌊x⌋₊
  have tf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (A j),eventually_ge_atTop (j:ℝ)] with x hx h
    exact Nat.le_findGreatest (Nat.le_floor h) hx
  have mf : Monotone f := by
    intro x y h
    unfold f
    exact Nat.findGreatest_mono (fun j hj => hj.trans h) (Nat.floor_mono h)
  refine ⟨fun x => scale (f x),fun _ => hp _,?_,decays.comp tf,?_⟩
  · intro x y h
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr (mf h)) 1)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(decays.comp tf).eventually_lt_const he,eventually_ge_atTop (A 0)] with x hs hx
  exact lt_trans (hA (f x) x (Nat.findGreatest_spec (P:=fun j => A j ≤ x) (Nat.zero_le ⌊x⌋₊) hx)) hs

theorem slow :
    ∃ (c : ℝ) (w : ℝ → ℝ), 0 < c ∧ HasConstant c ∧ (∀ x, 0 < w x) ∧ Antitone w ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) ∧
      ∀ v : ℝ → ℝ, (∀ᶠ x in atTop, 0 < v x) → Tendsto v atTop (𝓝 0) →
        Tendsto (fun x => w x / v x) atTop (𝓝 0) →
        Tendsto (fun x => ratio x (v x)) atTop (𝓝 c) := by
  obtain ⟨c,_,pc,h⟩ := Hooley.second_moment
  obtain ⟨w,p,m,s,t⟩ := select (c:=c) h
  exact ⟨c,w,pc,h,p,m,s,t,fun _ pv sv rel => transfer h pv (Eventually.of_forall p)
    sv rel (fun _ e => t.eventually_lt_const e)⟩

#print axioms transfer
#print axioms slow
end Shrink
