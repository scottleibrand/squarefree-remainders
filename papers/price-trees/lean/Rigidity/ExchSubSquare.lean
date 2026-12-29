import Rigidity.ExchSubPath

/-! Four simultaneous evaluations. A marked vertex is optional, all
ordinary vertices appear in all four evaluations. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}

variable {u : Slot k}

structure exchShadow (r : ℝ) (L : SplitRows k) (v : Slot k) (c d : Prices k) : Prop where
  ratio : exchRatio r (exchAnc L v) c d
  supp : ∀ i, i ∉ exchAnc L v → i ≠ v → d i = c i

structure exchSquare (r : ℝ) (L : SplitRows k) (v w : Slot k) (c d e f : Prices k) : Prop where
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  f0 : 0 ≤ f
  cd : exchShadow r L v c d
  ce : exchShadow r L w c e
  df : exchShadow r L w d f
  ef : exchShadow r L v e f
  det : exchDet r (exchAnc L v ∩ exchAnc L w) c d e f

def exchRun (L : SplitRows k) (r l : ℝ) (u : Slot k) (c : Prices k) :=
  exchNext r l u (exchAnc L u) c

theorem exchShadow.refl : exchShadow r L v c c := ⟨exchRatio_refl,fun _ _ _ => rfl⟩

theorem exchShadow.mark (hr : 0 < r) (hc : 0 ≤ c) :
    exchShadow r L v c (exchRun L r l v c) := by
  refine ⟨exchRatio.mark hr hc,fun i hi hi' => ?_⟩
  simp only [exchRun,exchNext,hi,hi',↓reduceIte]

theorem exchShadow.indep (h : exchShadow r L v c d) (hv : v ∉ Q)
    (hm : exchMeet U Q t) (hs : exchAnc L v ∩ Q ⊆ U) :
    exchR r l Q d t = exchR r l Q c t :=
  hm.indep hs (fun i hi ha => h.supp i ha fun e => hv (e ▸ hi))

theorem exchShadow.step (h : exchShadow r L v c d) (hr : 0 < r) (hl : l ≤ r*log 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : u ∉ exchAnc L v) (hv : v ∉ exchAnc L u) :
    exchShadow r L v (exchRun L r l u c) (exchRun L r l u d) := by
  obtain ⟨t,hm⟩ := exchChain.meet (P := exchAnc L v) (Q := exchAnc L u)
    exchAnc_chain exchAnc_chain
  refine ⟨h.ratio.step hr hl hc hd hm hu (h.indep hv hm inter_subset_left),?_⟩
  intro i hi hi'
  unfold exchRun exchNext
  by_cases hiu : i ∈ exchAnc L u
  · have same (a : ℕ) (ha : i.val ≤ a) :
        exchCost d (exchAnc L u) a k = exchCost c (exchAnc L u) a k := by
      apply exchCost_congr (fun _ _ _ => Iff.rfl)
      intro j hj hj' _
      refine h.supp _ ?_ (fun e => hv (e ▸ hj))
      intro hjv
      have e := hm.2.2 _ hjv hj
      exact hi ((hm.2.1 i ((ha.trans hj').trans_lt e)).mpr hiu)
    simp only [hiu,↓reduceIte,same _ le_rfl,same _ (Nat.le_succ _)]
  simp only [hiu,↓reduceIte,h.supp i hi hi']

theorem exchShadow.restrict (h : exchShadow r L v c d) (hu : exchChain L U)
    (hs : U ⊆ exchAnc L v) : exchRatio r U c d :=
  h.ratio.restrict exchAnc_chain hu hs

theorem exchSquare.diag (hc : 0 ≤ c) (he : 0 ≤ e) (h : exchShadow r L w c e) :
    exchSquare r L v w c c e e := by
  exact ⟨hc,hc,he,he,.refl,h,h,.refl,fun _ => le_rfl⟩

theorem exchSquare.swap (h : exchSquare r L v w c d e f) : exchSquare r L w v c e d f := by
  refine ⟨h.c0,h.e0,h.d0,h.f0,h.ce,h.cd,h.ef,h.df,?_⟩
  rw [inter_comm]
  exact fun a => (mul_comm _ _).le.trans (h.det a)

theorem exchSquare.price (h : exchSquare r L v w c d e f) (hr : 0 < r) (hrs : r ≤ s) :
    exchSquare s L v w c d e f := by
  have hu := exchChain.inter (P := exchAnc L v) (Q := exchAnc L w) exchAnc_chain exchAnc_chain
  refine ⟨h.c0,h.d0,h.e0,h.f0,
    ⟨h.cd.ratio.price h.c0 h.d0 hr hrs,h.cd.supp⟩,
    ⟨h.ce.ratio.price h.c0 h.e0 hr hrs,h.ce.supp⟩,
    ⟨h.df.ratio.price h.d0 h.f0 hr hrs,h.df.supp⟩,
    ⟨h.ef.ratio.price h.e0 h.f0 hr hrs,h.ef.supp⟩,
    h.det.price h.d0 h.f0 (fun _ => (h.ce.restrict hu inter_subset_right).1 _ _)
      (fun _ => (h.cd.restrict hu inter_subset_left).1 _ _)
      (fun _ => (h.ef.restrict hu inter_subset_left).1 _ _) hr hrs⟩

theorem exchSquare.mark (hr : 0 < r) (hl : l ≤ r*log 2) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : exchShadow r L w c e) (hv : v ∉ exchAnc L w) (hw : w ∉ exchAnc L v) :
    exchSquare r L v w c (exchRun L r l v c) e (exchRun L r l v e) := by
  refine ⟨hc,exchNext_nonneg hr hl hc,he,exchNext_nonneg hr hl he,
    .mark hr hc,h,h.step hr hl hc he hv hw,.mark hr he,?_⟩
  obtain ⟨t,hm⟩ := exchChain.meet (P := exchAnc L v ∩ exchAnc L w) (Q := exchAnc L v)
    (exchAnc_chain.inter exchAnc_chain) exchAnc_chain
  have eq := h.indep (l := l) hw hm (by rw [inter_comm])
  intro a
  unfold exchRun
  rw [hm.cover inter_subset_left hr,hm.cover inter_subset_left hr,eq]
  exact le_of_eq (by ring)


theorem exchSquare.step (h : exchSquare r L v w c d e f) (hr : 0 < r)
    (hl : l ≤ r*log 2) (hv : v ∉ exchAnc L u) (hw : w ∉ exchAnc L u)
    (hu : u ∉ exchAnc L v) (hu' : u ∉ exchAnc L w) :
    exchSquare r L v w (exchRun L r l u c) (exchRun L r l u d)
      (exchRun L r l u e) (exchRun L r l u f) := by
  refine ⟨exchNext_nonneg hr hl h.c0,exchNext_nonneg hr hl h.d0,
    exchNext_nonneg hr hl h.e0,exchNext_nonneg hr hl h.f0,
    h.cd.step hr hl h.c0 h.d0 hu hv,h.ce.step hr hl h.c0 h.e0 hu' hw,
    h.df.step hr hl h.d0 h.f0 hu' hw,h.ef.step hr hl h.e0 h.f0 hu hv,?_⟩
  have hvp : exchChain L (exchAnc L v) := exchAnc_chain
  have hwp : exchChain L (exchAnc L w) := exchAnc_chain
  have hup : exchChain L (exchAnc L u) := exchAnc_chain
  have hp := hvp.inter hwp
  obtain ⟨t,hm⟩ := hp.meet hup
  by_cases hs : exchAnc L v ∩ exchAnc L w ⊆ exchAnc L u
  · intro a
    unfold exchRun
    simp only [hm.cover hs hr]
    have mul (x y : Prices k) := mul_le_mul_of_nonneg_left (h.det a)
      (mul_nonneg (show 0 ≤ exchR r l (exchAnc L u) x t from exchR_nonneg)
        (show 0 ≤ exchR r l (exchAnc L u) y t from exchR_nonneg))
    rcases hup.fork hvp.1 hwp.1 with hf|hf
    · rw [h.cd.indep hv hm hf,h.ef.indep hv hm hf]
      linear_combination mul c e
    · rw [h.ce.indep hw hm hf,h.df.indep hw hm hf]
      linear_combination mul d c
  have h1 := hvp.shallow hwp.1 hup.1 hs
  have h2 : exchAnc L w ∩ exchAnc L u ⊆ exchAnc L v ∩ exchAnc L w := by
    rw [inter_comm (exchAnc L v)]
    exact hwp.shallow hvp.1 hup.1 (by rw [inter_comm]; exact hs)
  exact h.det.step hr h.c0 h.d0 h.e0 h.f0
    (h.cd.restrict hp inter_subset_left) (h.ce.restrict hp inter_subset_right)
    hm (fun hg => hu (mem_inter.mp hg).1)
    (h.cd.indep hv hm h1) (h.ce.indep hw hm h2)
    ((h.df.indep hw hm h2).trans (h.cd.indep hv hm h1))

theorem exchShadow.progress (h : exchShadow r L v c d) (hr : 0 < r) (hl : l ≤ r*log 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : v ∉ exchAnc L u) (hg : u ∈ exchAnc L v → d = c) :
    exchShadow r L v (exchRun L r l u c) (exchRun L r l u d) := by
  by_cases hu : u ∈ exchAnc L v
  · rw [hg hu]; exact .refl
  exact h.step hr hl hc hd hu hv

theorem exchSquare.progress (h : exchSquare r L v w c d e f) (hr : 0 < r)
    (hl : l ≤ r*log 2) (hv : v ∉ exchAnc L u) (hw : w ∉ exchAnc L u)
    (hg : u ∈ exchAnc L v → d = c ∧ f = e) (hg' : u ∈ exchAnc L w → e = c ∧ f = d) :
    exchSquare r L v w (exchRun L r l u c) (exchRun L r l u d)
      (exchRun L r l u e) (exchRun L r l u f) := by
  by_cases hu : u ∈ exchAnc L v
  · rw [(hg hu).1,(hg hu).2]
    exact .diag (exchNext_nonneg hr hl h.c0) (exchNext_nonneg hr hl h.e0)
      (h.ce.progress hr hl h.c0 h.e0 hw fun g => (hg' g).1)
  by_cases hu' : u ∈ exchAnc L w
  · rw [(hg' hu').1,(hg' hu').2]
    exact (exchSquare.diag (exchNext_nonneg hr hl h.c0) (exchNext_nonneg hr hl h.d0)
      (h.cd.step hr hl h.c0 h.d0 hu hv)).swap
  exact h.step hr hl hv hw hu hu'

theorem exchSquare.sum (h : exchSquare r L v w c d e f) (hr : 0 < r)
    (hne : v ≠ w) (hv : v ∉ exchAnc L w) (hw : w ∉ exchAnc L v) :
    (∑ i, d i) + ∑ i, e i ≤ (∑ i, c i) + ∑ i, f i := by
  let P := exchAnc L v ∩ exchAnc L w
  have hp : exchChain L P := exchAnc_chain.inter exchAnc_chain
  have h1 := h.cd.restrict hp inter_subset_left
  have h2 := h.ce.restrict hp inter_subset_right
  have hs : (∑ i ∈ P, d i) + ∑ i ∈ P, e i ≤ (∑ i ∈ P, c i) + ∑ i ∈ P, f i := by
    have he := exchMix_complement (exchD_nonneg hr h.c0) exchD_lt.le (h1.1 0 k) (h2.1 0 k)
      (exchD_nonneg hr h.f0) (h.det 0)
    simp only [exchD,sub_sub_cancel,← exp_add,exp_le_exp,← add_div,exchCost_all] at he
    exact by simpa only [P,← neg_add,neg_le_neg_iff] using (div_le_div_iff_of_pos_right hr).mp he
  have e' : ∀ i ∉ P, d i + e i = c i + f i := by
    intro i hi
    by_cases hg : i ∈ exchAnc L v ∨ i = v
    · have g1 : i ∉ exchAnc L w := by
        rcases hg with g|rfl
        · exact fun h => hi (mem_inter.mpr ⟨g,h⟩)
        exact hv
      have g2 : i ≠ w := fun e => hg.elim (fun j => hw (e ▸ j)) (fun j => hne (j.symm.trans e))
      rw [h.ce.supp i g1 g2,h.df.supp i g1 g2,add_comm]
    push Not at hg
    rw [h.cd.supp i hg.1 hg.2,h.ef.supp i hg.1 hg.2]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_sum_compl P,←sum_add_sum_compl P (fun i => c i + f i)]
  exact add_le_add (by simpa only [sum_add_distrib] using hs)
    (sum_le_sum fun i hi => (e' i (mem_compl.mp hi)).le)

end
end Rigidity
