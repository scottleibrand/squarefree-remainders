import AiryRecessive
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Real Filter
open scoped Topology
namespace AiryODE

theorem chord {u v : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt u (v x) x) :
    ∃ x ∈ Ioo a b, u b - u a = v x * (b-a) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope u v h
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  exact ⟨x,hx,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

theorem rise {u v : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt u (v x) x)
    (pos : ∀ x ∈ Ioo a b, 0 ≤ v x) : u a ≤ u b := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hx,e⟩ := chord h hd
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (pos x hx) (sub_nonneg.mpr h.le))

theorem fall {u v : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt u (v x) x)
    (neg : ∀ x ∈ Ioo a b, v x ≤ 0) : u b ≤ u a := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hx,e⟩ := chord h hd
  exact sub_nonpos.mp (e.symm ▸ mul_nonpos_of_nonpos_of_nonneg (neg x hx) (sub_nonneg.mpr h.le))

theorem Ai_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : Ai.f b ≤ Ai.f a :=
  fall h (fun x _ => Ai.df x) (fun _ hx => Ai_noninc (ha.trans hx.1.le))

theorem Ai_le {x : ℝ} (hx : 0 ≤ x) : Ai.f x ≤ 1 := by
  simpa using Ai_anti le_rfl hx

-- A positive solution on the entire negative half-line would be concave
-- there. Its slope would have to be nonpositive, contradicting f'' ≤ -1
-- to the left of -1 after normalization.
theorem exists_nonpos : ∃ x : ℝ, Ai.f x ≤ 0 := by
  by_contra! hf
  have anti {a b : ℝ} (h : a ≤ b) (hb : b ≤ 0) : Ai.g b ≤ Ai.g a :=
    fall h (fun x _ => Ai.dg x) (fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (ht.2.le.trans hb) (hf t).le)
  have neg (x : ℝ) (h : x ≤ 0) : Ai.g x ≤ 0 := by
    by_contra! g
    let y := x - Ai.f x / Ai.g x
    have hy : y < x := sub_lt_self _ (div_pos (hf x) g)
    obtain ⟨t,ht,e⟩ := chord hy (fun z _ => Ai.df z)
    have c : Ai.g x * (x-y) = Ai.f x := by
      unfold y
      rw [sub_sub_cancel, mul_div_cancel₀ _ g.ne']
    linarith only [hf y, c, e, mul_le_mul_of_nonneg_right (anti ht.2.le h)
      (sub_nonneg.mpr hy.le)]
  have high (x : ℝ) (h : x ≤ 0) : 1 ≤ Ai.f x := by
    rw [← Ai0]
    exact fall h (fun t _ => Ai.df t) (fun t ht => neg t ht.2.le)
  let y := Ai.g (-1) - 2
  have hy : y < -1 := by unfold y; linarith [neg (-1) (by norm_num)]
  obtain ⟨t,ht,e⟩ := chord hy (fun z _ => Ai.dg z)
  have tt : t ≤ 0 := by linarith [ht.2]
  have tg : t * Ai.f t ≤ -1 := by
    linarith [mul_le_mul_of_nonpos_left (high t tt) tt, ht.2]
  have b := mul_le_mul_of_nonneg_right tg (sub_nonneg.mpr hy.le)
  have ny := neg y (by linarith)
  unfold y at b e ny
  linarith

def Z : Set ℝ := {x | Ai.f x ≤ 0}
def z : ℝ := sSup Z

theorem Z_ne : Z.Nonempty := exists_nonpos
theorem Z_bound : BddAbove Z := by
  exact ⟨0,fun x hx => le_of_not_gt (fun h => (Ai_pos h.le).not_ge hx)⟩

theorem z_nonpos : Ai.f z ≤ 0 :=
  (isClosed_le Ai.cf continuous_const).csSup_mem Z_ne Z_bound

theorem z_neg : z < 0 := lt_of_not_ge fun h => (Ai_pos h).not_ge z_nonpos

theorem right_pos {x : ℝ} (h : z < x) : 0 < Ai.f x :=
  lt_of_not_ge (fun hx => h.not_ge (le_csSup Z_bound (show x ∈ Z from hx)))

theorem at_zero : Ai.f z = 0 := by
  apply le_antisymm z_nonpos
  by_contra! hn
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp
    (Ai.cf.continuousAt.eventually (gt_mem_nhds hn))
  have h := hg (show dist (z+δ/2) z < δ by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith)]; linarith)
  exact h.not_ge (right_pos (by linarith)).le

theorem at_zero_slope : 0 < Ai.g z := by
  have h := Ai_det z
  rw [at_zero] at h
  rcases lt_trichotomy (Ai.g z) 0 with hn|he|hp
  · obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp
      (Ai.cg.continuousAt.eventually (gt_mem_nhds hn))
    have ha : z < z+δ := by linarith
    have bad := fall ha.le (fun t _ => Ai.df t) (fun t ht => le_of_lt (hg
      (show dist t z < δ by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])))
    exact False.elim ((right_pos ha).not_ge (bad.trans at_zero.le))
  · rw [he] at h
    norm_num at h
  · exact hp

#print axioms z_neg
#print axioms right_pos
#print axioms at_zero
#print axioms at_zero_slope
end AiryODE
