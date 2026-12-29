import Rigidity.SharpInsertVacant

/-! The root's second child cannot have ratio at most three. Raise its
price to exactly three, so the first child precedes it in the price order.
A single update contracts the root loss by at least a factor of two. -/
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem SharpTrack.half_root (h : SharpTrack L p τ A T c)
    (hp : ∀ i, 0 < p i) (hf : ∀ i j, splitAncestor L i j → p i ≤ p j)
    (ha : lowerIdeal L A) (ho : lowerOrder L τ)
    (hv : v.val = 0) (hu : directSplit L v u) (hu' : u ∈ A) (ht : u ∈ T) :
    c v ≤ p v * (2 * log 2 - log 3) / 2 := by
  induction h with
  | start => simp at ht
  | @skip i T c h hi ih =>
    exact ih ((mem_insert.mp ht).resolve_left fun e => hi (e ▸ hu'))
  | @step i T c h hi hh hm he ih =>
    rcases mem_insert.mp ht with e|ht
    · subst i
      refine (sharp_update_half hp hf (h.nonneg hp hf) hu.1).trans (div_le_div_of_nonneg_right ?_
        (by norm_num))
      have h' := (h.path hp hf ha ho (ha _ _ hu.1 hu') (he _ (ho _ _ hu.1))).1
      simpa [(sharp_parent_zero (L:=L) (p:=p) hv).2] using h'
    have hn : v ≠ i := fun e => hm (e ▸ hh _ _ (ho _ _ hu.1) ht)
    exact (sharp_update_le hp hf (h.nonneg hp hf) hn).trans (ih ht)

theorem SharpFrame.adv_second (f : SharpFrame L p τ A w c)
    (hv : v.val = 0) (hd : directSplit L v w) (hu : directSplit L v u)
    (hu' : u ∈ A) (ht : p u < p w) :
    p v * (log 3 / 2) ≤ sharpAdv L p B c w x := by
  refine le_trans ?_ (f.adv_sum hd)
  have hh := f.track.half_root f.pos f.weak f.ideal f.order hv hu hu'
    (sharpBefore_mem.mpr (f.sorted _ _ ht))
  rw [(sharp_parent_zero (L:=L) (p:=p) hv).2,insert_empty_eq,sum_singleton]
  linarith

theorem SharpSeries.second (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hd : directSplit L v w) (hu : directSplit L v u) (hv : v.val = 0)
    (hw : w ∈ bottomSet L) (_hb : u ∈ bottomSet L) (ht : τ u < τ w) :
    3 < p w / p v := by
  have hp := h.cone
  have hu' := h.vacant hk hc hu (sharp_first_vacant hc h.chronology hd hu ht) hv
  have hu'' : p u < 3 * p v :=
    hu'.trans_lt (mul_lt_mul_of_pos_right (by linarith [sharp_ratio_bounds.2]) (hp.1 v))
  rw [lt_div_iff₀ (hp.1 v)]
  by_contra! hle
  let q : Prices k := fun i => if i = w then 3 * p v else p i
  have eq (i : Slot k) (hi : i ≠ w) : q i = p i := ite_eq_right hi
  have eqw : q w = 3 * p v := ite_eq_left rfl
  have hm (i) : p i ≤ q i := by by_cases hi : i = w <;> simp [hi,eq,eqw,hle]
  have hq : lowerCone L q := by
    refine ⟨fun i => (hp.1 i).trans_le (hm i),fun i j he => ?_⟩
    rw [eq i (fun e => ancestor_not_bottom he (e.symm ▸ hw))]
    exact (hp.2 i j he).trans (hm j)
  obtain ⟨ha,hb,hh⟩ := h.before hd
  have hn : w ∉ sharpBefore τ w := by simp
  have hf (i) (hi : i ∈ sharpBefore τ w) : q i = p i := eq i (fun e => hn (e ▸ hi))
  have hprog := lowerSurplus_progress hk hc hp ha hn hb hf (hm w)
  obtain ⟨σ,c,f⟩ := sharp_frame_cone hk hc hq ha hb hn
  have hlt : q u < q w := by rw [eq u (fun e => ht.ne (congrArg τ e)),eqw]; exact hu''
  have hs : q w * sharpQ < q v * (log 3 / 2) := by
    rw [eqw,eq v hd.1.1.ne,mul_comm (3:ℝ),mul_assoc]
    apply mul_lt_mul_of_pos_left _ (hp.1 _)
    unfold sharpQ
    linarith [precise_q.2,log_three_gt_d9]
  have hg := f.gain_neg fun _ => sharpGain_neg (hq.1 _) (hs.trans_le
    (f.adv_second hv hd hu (sharpBefore_mem.mpr ht) hlt))
  rw [lowerSurplus_congr hf] at hg
  linarith [hm w]

end
end Rigidity
