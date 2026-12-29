import Rigidity.PatternCount
import Rigidity.FreshLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalitiesPow

/-!
Conditional collision argument in the proof of the direct tree transfer.
All probability spaces are finite.  An ordered list is an outcome of a
conditional law at fixed cell counts.  Its two mark arrays have a common
law independent of that list.  Histories can depend on both arrays, but
cannot depend on the list.
-/
namespace Rigidity
open Finset Filter
open scoped Classical
noncomputable section

variable {k : ℕ} {A X H V : Type} [Fintype A] [Fintype X] [Fintype H]

structure HistoryLaw (I : Type) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

/-- Given the unchosen positions, a collision has at most one completion.
At least M completions have weights comparable within K.  The completion
set may be a subset of the fiber. -/
def pivotControl (w : HistoryLaw A) (E : A → Prop) (q : ℝ) : Prop :=
  ∃ (O : Type) (outside : A → O) (M K : ℝ), 0 < M ∧ 0 ≤ K ∧ K / M ≤ q ∧
    (∀ a b, E a → E b → outside a = outside b → a = b) ∧
    ∀ a, E a → ∃ C : Finset A, M ≤ C.card ∧
      ∀ b ∈ C, outside b = outside a ∧ w.mass a ≤ K * w.mass b

theorem tree_hit_of_pivotControl {w : HistoryLaw A} {E : A → Prop} {q : ℝ}
    (hp : pivotControl w E q) : (∑ a, if E a then w.mass a else 0) ≤ q := by
  obtain ⟨O,out,M,K,hM,hK,hq,hu,hc⟩ := hp
  let R := univ.image out
  have hr : ∀ a ∈ (univ : Finset A), out a ∈ R := fun a ha => mem_image_of_mem _ ha
  have hq0 : 0 ≤ q := le_trans (div_nonneg hK hM.le) hq
  rw [← sum_fiberwise_of_maps_to hr]
  calc
    _ ≤ ∑ o ∈ R, q * (∑ b : A with out b = o, w.mass b) := by
      refine sum_le_sum fun o _ => ?_
      let T := univ.filter (fun b : A => out b = o)
      change (∑ a ∈ T, if E a then w.mass a else 0) ≤ q * (∑ b ∈ T, w.mass b)
      have ht : 0 ≤ ∑ b ∈ T, w.mass b := sum_nonneg fun b _ => w.nonneg b
      by_cases he : ∃ a ∈ T, E a
      · obtain ⟨a,ha,hae⟩ := he
        have ho := (mem_filter.mp ha).2
        obtain ⟨C,hC,hb⟩ := hc a hae
        have hi : C ⊆ T := fun b h => mem_filter.mpr ⟨mem_univ _,(hb b h).1.trans ho⟩
        rw [sum_eq_single_of_mem a ha,ite_eq_left hae]
        · calc
            _ ≤ (K / M) * (∑ b ∈ T, w.mass b) := by
              rw [div_mul_eq_mul_div,le_div_iff₀ hM,mul_comm]
              calc
                _ ≤ C.card * w.mass a := mul_le_mul_of_nonneg_right hC (w.nonneg a)
                _ = ∑ _b ∈ C, w.mass a := by rw [sum_const,nsmul_eq_mul]
                _ ≤ ∑ b ∈ C, K * w.mass b := sum_le_sum fun b h => (hb b h).2
                _ ≤ _ := by
                  rw [← mul_sum]
                  exact mul_le_mul_of_nonneg_left
                    (sum_le_sum_of_subset_of_nonneg hi fun b _ _ => w.nonneg b) hK
            _ ≤ _ := mul_le_mul_of_nonneg_right hq ht
        · intro b hb' hne
          exact ite_eq_right fun he' => hne (hu b a he' hae ((mem_filter.mp hb').2.trans ho.symm))
      · rw [sum_eq_zero (fun a ha => ite_eq_right (fun h => he ⟨a,ha,h⟩))]
        exact mul_nonneg hq0 ht
    _ = _ := by rw [← mul_sum,sum_fiberwise_of_maps_to hr,w.total,mul_one]

theorem fractional_sum_subadditive {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {I : Type} (s : Finset I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i)^θ ≤ ∑ i ∈ s, (f i)^θ := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ.ne']
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hf i) (sum_nonneg fun j _ => hf j) hθ.le hθ').trans
      (add_le_add le_rfl ih)

theorem conditional_fractional_jensen {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (w : HistoryLaw A) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) :
    (∑ a, w.mass a * p a ^ θ) ≤ (∑ a, w.mass a * p a) ^ θ := by
  simpa only [smul_eq_mul] using
    (Real.concaveOn_rpow hθ.le hθ').le_map_sum (p := p)
      (fun i _ => w.nonneg i) w.total (fun i _ => hp i)

def collisionPower (m : HistoryLaw X) (v : X → V) (θ : ℝ) : ℝ :=
  ∑ x, m.mass x * (∑ y, if v y = v x then m.mass y else 0)^θ

def historyMass (m : HistoryLaw X) (h : X → X → H) (x : X) (u : H) : ℝ :=
  ∑ y with h x y = u, m.mass y

def historyHit (m : HistoryLaw X) (h : X → X → H) (v : X → V) (x : X) (u : H) : ℝ :=
  ∑ y with h x y = u, if v y = v x then m.mass y else 0

theorem history_decomposition (m : HistoryLaw X) (h : X → X → H) (v : X → V) (x : X) :
    (∑ u, historyHit m h v x u) = ∑ y, if v y = v x then m.mass y else 0 :=
  sum_fiberwise univ (h x) _

omit [Fintype H] in
theorem historyHit_nonneg (m : HistoryLaw X) (h : X → X → H) (v : X → V) (x : X) (u : H) :
    0 ≤ historyHit m h v x u := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact m.nonneg y
  · exact le_rfl

omit [Fintype H] in
theorem historyHit_mean_le_support (w : HistoryLaw A) (m : HistoryLaw X) (h : X → X → H)
    (v : A → X → V) (q : H → ℝ)
    (x : X) (hp : ∀ y, 0 < m.mass y → pivotControl w
      (fun a => v a y = v a x) (q (h x y))) (u : H) :
    (∑ a, w.mass a * historyHit m h (v a) x u) ≤ q u * historyMass m h x u := by
  unfold historyHit historyMass
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  have hu := (mem_filter.mp hy).2
  rcases (m.nonneg y).eq_or_lt with hy0|hy0
  · simp [← hy0]
  have hh := tree_hit_of_pivotControl (hp y hy0)
  rw [hu] at hh
  convert mul_le_mul_of_nonneg_right hh (m.nonneg y) using 1
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases e : v a y = v a x <;> simp [e]

omit [Fintype H] in
theorem historyHit_mean_le (w : HistoryLaw A) (m : HistoryLaw X) (h : X → X → H)
    (v : A → X → V) (q : H → ℝ)
    (hp : ∀ x y, pivotControl w (fun a => v a y = v a x) (q (h x y))) (x : X) (u : H) :
    (∑ a, w.mass a * historyHit m h (v a) x u) ≤ q u * historyMass m h x u :=
  historyHit_mean_le_support w m h v q x (fun y _ => hp x y) u

def historyCost (m : HistoryLaw X) (h : X → X → H) (q : H → ℝ) (θ : ℝ) : ℝ :=
  ∑ u, (q u)^θ * (∑ x, m.mass x * (historyMass m h x u)^θ)

theorem conditional_history_bound_support (w : HistoryLaw A) (m : HistoryLaw X) (h : X → X → H)
    (v : A → X → V) (q : H → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hp : ∀ x y, 0 < m.mass x → 0 < m.mass y → pivotControl w (fun a => v a y = v a x) (q (h x y)))
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (∑ a, w.mass a * collisionPower m (v a) θ) ≤ historyCost m h q θ := by
  have hxu (x : X) (hx : 0 < m.mass x) (u : H) :
      (∑ a, w.mass a * (historyHit m h (v a) x u)^θ) ≤
      (q u)^θ * (historyMass m h x u)^θ := by
    have hn : 0 ≤ historyMass m h x u := sum_nonneg fun y _ => m.nonneg y
    rw [← Real.mul_rpow (hq u) hn]
    exact (conditional_fractional_jensen hθ hθ' w _ (fun a => historyHit_nonneg m h (v a) x u)).trans
      (Real.rpow_le_rpow (sum_nonneg fun a _ => mul_nonneg (w.nonneg a)
        (historyHit_nonneg m h (v a) x u)) (historyHit_mean_le_support w m h v q x (fun y => hp x y hx) u) hθ.le)
  unfold collisionPower historyCost
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset H))]
  refine sum_le_sum fun x _ => ?_
  rcases (m.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  calc
    _ ≤ ∑ a, w.mass a * (m.mass x * ∑ u, (historyHit m h (v a) x u)^θ) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (m.nonneg x)) (w.nonneg a)
      rw [← history_decomposition m h (v a) x]
      exact fractional_sum_subadditive hθ hθ' univ _ (historyHit_nonneg m h (v a) x)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      convert mul_le_mul_of_nonneg_left (hxu x hx u) (m.nonneg x) using 1
      · rw [mul_sum]
        exact sum_congr rfl fun a _ => mul_left_comm _ _ _
      · exact mul_left_comm _ _ _

theorem conditional_history_bound (w : HistoryLaw A) (m : HistoryLaw X) (h : X → X → H)
    (v : A → X → V) (q : H → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hp : ∀ x y, pivotControl w (fun a => v a y = v a x) (q (h x y)))
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (∑ a, w.mass a * collisionPower m (v a) θ) ≤ historyCost m h q θ :=
  conditional_history_bound_support w m h v q hq (fun x y _ _ => hp x y) hθ hθ'

/-- Actual (1+θ)-moment as the θ-moment of a conditional collision.
The equivalence reindexes old labels by their positions in an ordered list. -/
theorem markedMoment_eq_collisionPower (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ)
    (m : HistoryLaw X) (e : X ≃ GridMarks k B) (hw : ∀ x, m.mass x = markWeight μ B (e x))
    {θ : ℝ} (hθ : 0 < θ) :
    markedMoment L μ B θ = collisionPower m (fun x => markedVector L B (e x)) θ := by
  have hr : ∀ z ∈ liveMarks μ B, markedVector L B z ∈ markedSupport L μ B :=
    fun _ h => mem_image_of_mem _ h
  have hm (v : Fin (k-1) → ℤ) :
      markedMass L μ B v = ∑ y, if markedVector L B (e y) = v then m.mass y else 0 := by
    unfold markedMass liveMarks
    rw [filter_comm,sum_filter_ne_zero,sum_filter]
    exact (Fintype.sum_equiv e _ _ (by intro y; rw [hw y])).symm
  calc
    _ = ∑ z ∈ liveMarks μ B, markWeight μ B z * (markedMass L μ B (markedVector L B z))^θ := by
      rw [← sum_fiberwise_of_maps_to hr]
      refine sum_congr rfl fun v _ => ?_
      rw [Real.rpow_add_of_nonneg (markedMass_nonneg L μ B v) zero_le_one hθ.le,Real.rpow_one]
      conv_lhs => lhs; unfold markedMass
      rw [sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = ∑ z, markWeight μ B z * (markedMass L μ B (markedVector L B z))^θ := by
      apply sum_subset (filter_subset _ _)
      intro z hz h
      have hz0 : markWeight μ B z = 0 := by_contra fun h' => h (mem_filter.mpr ⟨hz,h'⟩)
      rw [hz0,zero_mul]
    _ = _ := by
      unfold collisionPower
      apply Eq.symm
      refine Fintype.sum_equiv e _ _ fun y => ?_
      rw [hw y,hm]
      congr 2
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : markedVector L B (e z) = markedVector L B (e y) <;> simp [hz]

omit [Fintype H] in
/-- A total history function can use existing labels on the null part
of the cube. Each null array is replaced by a fixed positive-mass array. -/
theorem completeHistory (m : HistoryLaw X)
    (f : {x // 0 < m.mass x} → {x // 0 < m.mass x} → H) :
    ∃ h : X → X → H,
      (∀ x y (hx : 0 < m.mass x) (hy : 0 < m.mass y), h x y = f ⟨x,hx⟩ ⟨y,hy⟩) ∧
      ∀ x y, ∃ u v, h x y = f u v := by
  have exists_pos : ∃ z, 0 < m.mass z := by
    by_contra! hn
    have hz : ∑ z, m.mass z ≤ 0 := sum_nonpos fun z _ => hn z
    rw [m.total] at hz
    exact one_pos.not_ge hz
  obtain ⟨z,hz⟩ := exists_pos
  let lift := fun x => if h : 0 < m.mass x then (⟨x,h⟩ : {y // 0 < m.mass y}) else ⟨z,hz⟩
  refine ⟨fun x y => f (lift x) (lift y), ?_, fun x y => ⟨lift x,lift y,rfl⟩⟩
  intro x y hx hy
  simp [lift,hx,hy]

/-- The cost is invariant under any reassignment of null pairs. -/
theorem historyCost_congr_support (m : HistoryLaw X) {h g : X → X → H}
    (he : ∀ x y, 0 < m.mass x → 0 < m.mass y → h x y = g x y)
    (q : H → ℝ) (θ : ℝ) : historyCost m h q θ = historyCost m g q θ := by
  apply sum_congr rfl
  intro u _
  congr 1
  apply sum_congr rfl
  intro x _
  rcases (m.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  have hm : historyMass m h x u = historyMass m g x u := by
    unfold historyMass
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro y _
    rcases (m.nonneg y).eq_or_lt with hy|hy
    · simp [← hy]
    rw [he _ _ hx hy]
  rw [hm]

/-- One count vector. The chart reorders labels, preserving mark weights.
The estimate is required only at counts satisfying the count cutoff.
The event G can impose an additional box restriction on individual lists.
Although chart is a bijection on the whole cube, only pairs with positive
mark mass need to be assigned a valid span history. -/
structure HistoryBatch (L : SplitRows k) (μ : GridMarkLaw k) (G : Finset ℕ → Prop) where
  A : Type
  X : Type
  H : Type
  [finA : Fintype A]
  [finX : Fintype X]
  [finH : Fintype H]
  lists : HistoryLaw A
  marks : HistoryLaw X
  sample : A → Finset ℕ
  chart : ∀ a, X ≃ GridMarks k (sample a)
  transport : ∀ a x, marks.mass x = markWeight μ (sample a) (chart a x)
  hist : X → X → H
  q : H → ℝ
  q0 : ∀ u, 0 ≤ q u
  good : Prop
  cutoff : ∀ a, G (sample a) → good
  pivot : good → ∀ x y, 0 < marks.mass x → 0 < marks.mass y → pivotControl lists (fun a =>
    markedVector L (sample a) (chart a y) = markedVector L (sample a) (chart a x)) (q (hist x y))

attribute [instance] HistoryBatch.finA HistoryBatch.finX HistoryBatch.finH

variable {L : SplitRows k} {μ : GridMarkLaw k} {G : Finset ℕ → Prop}

def HistoryBatch.cost (P : HistoryBatch L μ G) (θ : ℝ) : ℝ :=
  if P.good then historyCost P.marks P.hist P.q θ else 0

theorem historyBatch_bound (P : HistoryBatch L μ G) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (∑ a, P.lists.mass a *
      (if G (P.sample a) then markedMoment L μ (P.sample a) θ else 0)) ≤ P.cost θ := by
  unfold HistoryBatch.cost
  by_cases hg : P.good
  · rw [ite_eq_left hg]
    refine le_trans ?_ (conditional_history_bound_support P.lists P.marks P.hist (fun a x =>
      markedVector L (P.sample a) (P.chart a x)) P.q P.q0 (P.pivot hg) hθ hθ')
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.lists.nonneg a)
    rw [← markedMoment_eq_collisionPower L μ (P.sample a) P.marks (P.chart a) (P.transport a) hθ]
    split
    · exact le_rfl
    · exact sum_nonneg fun v _ => Real.rpow_nonneg (markedMass_nonneg L μ (P.sample a) v) _
  · have hno (a : P.A) : ¬ G (P.sample a) := fun h => hg (P.cutoff a h)
    simp [hg,hno]

/-- Disintegration of the actual Bernoulli law. It suffices to match the
old sample distribution for all tests, independently of any moments. -/
def historyDisintegration {I : Type} [Fintype I] (D : ℝ) (S : Finset ℕ)
    (counts : HistoryLaw I) (P : I → HistoryBatch L μ G) : Prop :=
  ∀ f : Finset ℕ → ℝ,
    (∑ A ∈ (ambient D).powerset, atomWeight (ambient D) A * f (A ∩ S)) =
      ∑ i, counts.mass i * ∑ a, (P i).lists.mass a * f ((P i).sample a)

theorem markedMoment_history_bound {I : Type} [Fintype I] {D θ : ℝ} {S : Finset ℕ}
    {counts : HistoryLaw I} {P : I → HistoryBatch L μ G}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : historyDisintegration D S counts P) :
    (∑ A ∈ (ambient D).powerset, if G (A ∩ S) then
      atomWeight (ambient D) A * markedMoment L μ (A ∩ S) θ else 0) ≤
       ∑ i, counts.mass i * (P i).cost θ := by
  have he := hd (fun B => if G B then markedMoment L μ B θ else 0)
  simp only [mul_ite,mul_zero] at he
  rw [he]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (counts.nonneg i)
  simpa only [mul_ite,mul_zero] using historyBatch_bound (P i) hθ hθ'

def gridHistories (L : SplitRows k) (N : Fin (k-1) → ℕ) (D δ C θ : ℝ) (S : Finset ℕ) : Prop :=
  ∃ (G : Finset ℕ → Prop) (μ : GridMarkLaw k) (I : Type) (_ : Fintype I)
      (counts : HistoryLaw I) (P : I → HistoryBatch L μ G),
    logProb D (fun A => ¬ G (A ∩ S)) ≤ δ/2 ∧
    (∀ B ⊆ S, G B → ∀ x ∈ markedSupport L μ B, boundedBox N x) ∧
    historyDisintegration D S counts P ∧
    (∑ i, counts.mass i * (P i).cost θ) ≤ (δ/4) * (C / gridVolume N)^θ

theorem gridMoment_of_histories {N : Fin (k-1) → ℕ} {D δ C θ : ℝ} {S : Finset ℕ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (h : gridHistories L N D δ C θ S) :
    gridMoment L N D δ C θ S := by
  obtain ⟨G,μ,I,fi,counts,P,he,hb,hd,hc⟩ := h
  exact ⟨G,μ,hθ,he,hb,(markedMoment_history_bound hθ hθ' hd).trans hc⟩

def historySchedule (k : ℕ) (b : ℝ) : Prop :=
  ∃ (L : SplitRows k) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N (1/(2*C)) ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        gridHistories L N D δ C θ (S j)

theorem momentSchedule_of_historySchedule {b : ℝ} (h : historySchedule k b) :
    momentSchedule k b := by
  obtain ⟨L,θ,hθ,hθ',hh⟩ := h
  refine ⟨L,θ,hθ,hθ',fun δ hδ => ?_⟩
  obtain ⟨C,hC,hH⟩ := hh δ hδ
  refine ⟨C,hC,fun J => ?_⟩
  filter_upwards [hH J] with D hD
  obtain ⟨S,hS,ht,hG⟩ := hD
  refine ⟨S,hS,ht,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hd,hdis,hsub,hg⟩ := hG j hj
  exact ⟨N,hn,hl,hd,hdis,hsub,gridMoment_of_histories hθ hθ'.le hg⟩

theorem pairSchedule_of_historySchedule {b : ℝ} (hk : 2 ≤ k) (h : historySchedule k b) :
    pairSchedule k b := pairSchedule_of_momentSchedule hk (momentSchedule_of_historySchedule h)

/-! Removing the history restrictions except for membership in the prior
span at the non-jump positions. The relation can be the universal
relation at a jump, contributing exactly one. -/
variable {P Z : Type} [Fintype P] [Fintype Z]

def compatibleMass (r : HistoryLaw Z) (R : Z → Z → Prop) (x : Z) : ℝ :=
  ∑ y, if R x y then r.mass y else 0

def historyPhi (r : HistoryLaw Z) (R : Z → Z → Prop) (θ : ℝ) : ℝ :=
  ∑ x, r.mass x * (compatibleMass r R x)^θ

theorem historyPhi_universal (r : HistoryLaw Z) (θ : ℝ) :
    historyPhi r (fun _ _ => True) θ = 1 := by
  simp [historyPhi,compatibleMass,r.total]

omit [Fintype H] in
theorem historyMass_le_product_support (m : HistoryLaw X) (h : X → X → H)
    (e : X ≃ (P → Z)) (r : P → HistoryLaw Z) (hm : ∀ x, m.mass x = ∏ p, (r p).mass (e x p))
    (u : H) (R : P → Z → Z → Prop)
    (x : X) (hr : ∀ y, 0 < m.mass y → h x y = u → ∀ p, R p (e x p) (e y p)) :
    historyMass m h x u ≤ ∏ p, compatibleMass (r p) (R p) (e x p) := by
  let f (p : P) (z : Z) := if R p (e x p) z then (r p).mass z else 0
  change _ ≤ ∏ p, ∑ z, f p z
  rw [Fintype.prod_sum (κ := fun _ : P => Z),← e.sum_comp]
  unfold historyMass
  rw [sum_filter]
  refine sum_le_sum fun y _ => ?_
  have hn : 0 ≤ ∏ p, f p (e y p) := prod_nonneg fun p _ => by
    unfold f
    split
    · exact (r p).nonneg _
    · exact le_rfl
  by_cases hu : h x y = u
  · rw [ite_eq_left hu]
    rcases (m.nonneg y).eq_or_lt with hy|hy
    · rwa [← hy]
    rw [hm]
    exact le_of_eq (prod_congr rfl fun p _ => (ite_eq_left (hr y hy hu p)).symm)
  · rwa [ite_eq_right hu]

omit [Fintype H] in
theorem historyMass_le_product (m : HistoryLaw X) (h : X → X → H)
    (e : X ≃ (P → Z)) (r : P → HistoryLaw Z) (hm : ∀ x, m.mass x = ∏ p, (r p).mass (e x p))
    (u : H) (R : P → Z → Z → Prop)
    (hr : ∀ x y, h x y = u → ∀ p, R p (e x p) (e y p)) (x : X) :
    historyMass m h x u ≤ ∏ p, compatibleMass (r p) (R p) (e x p) :=
  historyMass_le_product_support m h e r hm u R x (fun y _ => hr x y)

theorem historyCost_le_product_support (m : HistoryLaw X) (h : X → X → H)
    (e : X ≃ (P → Z)) (r : P → HistoryLaw Z) (hm : ∀ x, m.mass x = ∏ p, (r p).mass (e x p))
    (q : H → ℝ) (hq : ∀ u, 0 ≤ q u) (R : H → P → Z → Z → Prop)
    (hr : ∀ x y, 0 < m.mass x → 0 < m.mass y → ∀ p, R (h x y) p (e x p) (e y p)) {θ : ℝ} (hθ : 0 ≤ θ) :
    historyCost m h q θ ≤ ∑ u, (q u)^θ * ∏ p, historyPhi (r p) (R u p) θ := by
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hq u) θ)
  unfold historyPhi
  rw [Fintype.prod_sum (κ := fun _ : P => Z),← e.sum_comp]
  refine sum_le_sum fun x _ => ?_
  rw [prod_mul_distrib, ← hm x,Real.finsetProd_rpow]
  · rcases (m.nonneg x).eq_or_lt with hx|hx
    · simp [← hx]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (sum_nonneg fun y _ => m.nonneg y)
      (historyMass_le_product_support m h e r hm u (R u) x
        (fun y hy he => he ▸ hr x y hx hy)) hθ) (m.nonneg x)
  · intro p _
    unfold compatibleMass
    exact sum_nonneg fun z _ => by split <;> [exact (r p).nonneg _; exact le_rfl]

theorem historyCost_le_product (m : HistoryLaw X) (h : X → X → H)
    (e : X ≃ (P → Z)) (r : P → HistoryLaw Z) (hm : ∀ x, m.mass x = ∏ p, (r p).mass (e x p))
    (q : H → ℝ) (hq : ∀ u, 0 ≤ q u) (R : H → P → Z → Z → Prop)
    (hr : ∀ x y p, R (h x y) p (e x p) (e y p)) {θ : ℝ} (hθ : 0 ≤ θ) :
    historyCost m h q θ ≤ ∑ u, (q u)^θ * ∏ p, historyPhi (r p) (R u p) θ :=
  historyCost_le_product_support m h e r hm q hq R (fun x y _ _ => hr x y) hθ

/-! Distinguished positions. Select disjoint pools of admissible
replacement labels within each whole cell after deleting the fixed
outside labels. A tuple with one choice from each pool gives a valid
completion. The bound is a product, with one factor per pivot. -/

omit [Fintype A] in
theorem independent_pivot_unique {O : Type} {d : ℕ} (outside : A → O)
    (pos : A → P → ℕ) (hi : ∀ a b, outside a = outside b → pos a = pos b → a = b)
    (col : P → Fin d → ℚ) (hl : LinearIndependent ℚ col) (rhs : O → Fin d → ℚ)
    (E : A → Prop) (he : ∀ a, E a → ∑ p, (pos a p : ℚ) • col p = rhs (outside a))
    (a b : A) (ha : E a) (hb : E b) (ho : outside a = outside b) : a = b := by
  apply hi a b ho
  have hh : ∑ p, ((pos a p : ℚ) - (pos b p : ℚ)) • col p = 0 := by
    simp only [sub_smul,sum_sub_distrib,he a ha,he b hb,ho,sub_self]
  funext p
  exact Nat.cast_inj.mp (sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hl) _ hh p))

theorem pivotControl_of_pools {O : Type} (w : HistoryLaw A) (E : A → Prop)
    (outside : A → O) (pos : A → P → ℕ) (hpos : ∀ a p, 1 < pos a p)
    (hu : ∀ a b, E a → E b → outside a = outside b → a = b)
    (c : O → ℝ) (hc : ∀ o, 0 ≤ c o)
    (hw : ∀ a, w.mass a = c (outside a) * ∏ p, ((pos a p : ℝ) - 1)⁻¹)
    (K M : P → ℝ) (hk : ∀ p, 0 ≤ K p) (hm : ∀ p, 0 < M p)
    (hcomp : ∀ a b, outside b = outside a → ∀ p,
      (pos b p : ℝ) - 1 ≤ K p * ((pos a p : ℝ) - 1))
    (hp : ∀ a, E a → ∃ T : P → Finset ℕ, (∀ p, M p ≤ (T p).card) ∧
      ∀ f : (p : P) → ↥(T p), ∃ b, outside b = outside a ∧ ∀ p, pos b p = (f p).val)
    {q : ℝ} (hq : (∏ p, K p / M p) ≤ q) : pivotControl w E q := by
  rw [prod_div_distrib] at hq
  refine ⟨O,outside,_,_,prod_pos (fun p _ => hm p),prod_nonneg (fun p _ => hk p),hq,hu,?_⟩
  intro a ha
  obtain ⟨T,hT,hn⟩ := hp a ha
  choose b hb hposb using hn
  have hi : Function.Injective b := by
    intro f g h
    funext p
    apply Subtype.ext
    rw [← hposb f p,← hposb g p,h]
  refine ⟨univ.image b,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_pi,Nat.cast_prod]
    exact prod_le_prod₀ (fun p _ => (hm p).le) (fun p _ => by simpa using hT p)
  · intro y hy
    obtain ⟨f,_,rfl⟩ := mem_image.mp hy
    refine ⟨hb f,?_⟩
    rw [hw,hw,hb f,mul_left_comm _ (c _),← prod_mul_distrib]
    have h1 (z : A) (p : P) : 0 < (pos z p : ℝ) - 1 :=
      sub_pos.mpr (Nat.one_lt_cast.mpr (hpos z p))
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun p _ => inv_nonneg.mpr (h1 a p).le) ?_) (hc _)
    intro p _
    rw [inv_le_iff_one_le_mul₀ (h1 a p),mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (h1 (b f) p),
      one_mul]
    exact hcomp a (b f) (hb f) p

/-- Averaging products in the original, unconditioned logarithmic law.
A factor at label n can be the no-jump Φ of its entire cell. -/
theorem bernoulli_history_product {D : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D)
    (f : ℕ → ℝ) (hf : ∀ n ∈ S, 0 ≤ f n) :
    (∑ A ∈ (ambient D).powerset,
      atomWeight (ambient D) A * ∏ n ∈ A ∩ S, f n) ≤
      Real.exp (∑ n ∈ S, (f n - 1) / n) := by
  let g (n : ℕ) := if n ∈ S then f n else 1
  have hg (n : ℕ) : 0 ≤ g n := by
    unfold g
    split
    · exact hf _ ‹_›
    · exact zero_le_one
  have he : (∑ n ∈ S, (f n - 1) / n) = ∑ n ∈ ambient D, (g n - 1) / n := by
    simp only [g,ite_sub,sub_self,ite_div,zero_div]
    rw [sum_ite_mem,inter_eq_right.mpr hs]
  rw [he,Real.exp_sum]
  calc
    _ = ∏ n ∈ ambient D, ((1:ℝ)/n * g n + (1-1/(n:ℝ))) := by
      rw [prod_add (fun n : ℕ => (1:ℝ)/n * g n) (fun n => 1-1/(n:ℝ))]
      refine sum_congr rfl fun A _ => ?_
      rw [prod_mul_distrib,atomWeight,← prod_ite_mem]
      change _ * _ * (∏ n ∈ A, g n) = _
      ring
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro n hn
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hn'
        exact add_nonneg (mul_nonneg (by positivity) (hg n)) (sub_nonneg.mpr (by simpa using hi))
      · intro n _
        convert Real.add_one_le_exp ((g n - 1) / n) using 1
        ring

/-- A common finite history set can now be summed before estimating the
remaining deterministic exponents. Extra histories with nonnegative
costs may be included; no bound on the number of count vectors occurs. -/
theorem history_average_le_exp {I : Type} [Fintype I] {D θ : ℝ} {S : Finset ℕ}
    {counts : HistoryLaw I} {P : I → HistoryBatch L μ G}
    (hs : S ⊆ ambient D) (hd : historyDisintegration D S counts P)
    (q : H → ℝ) (hq : ∀ u, 0 ≤ q u) (f : H → ℕ → ℝ) (hf : ∀ u n, n ∈ S → 0 ≤ f u n)
    (hc : ∀ i, (P i).good → ∀ a,
      (P i).cost θ ≤ ∑ u, (q u)^θ * ∏ n ∈ (P i).sample a, f u n)
    (hS : ∀ i a, (P i).sample a ⊆ S) :
    (∑ i, counts.mass i * (P i).cost θ) ≤
      ∑ u, (q u)^θ * Real.exp (∑ n ∈ S, (f u n - 1) / n) := by
  let F (B : Finset ℕ) : ℝ := ∑ u, (q u)^θ * ∏ n ∈ B, f u n
  have hF (i : I) (a : (P i).A) : (P i).cost θ ≤ F ((P i).sample a) := by
    by_cases hg : (P i).good
    · exact hc i hg a
    · rw [HistoryBatch.cost,ite_eq_right hg]
      exact sum_nonneg fun u _ => mul_nonneg (Real.rpow_nonneg (hq u) _)
        (prod_nonneg fun n hn => hf u n (hS i a hn))
  calc
    _ ≤ ∑ i, counts.mass i * ∑ a, (P i).lists.mass a * F ((P i).sample a) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (counts.nonneg i)
      have h := sum_le_sum (s := univ) fun a _ =>
        mul_le_mul_of_nonneg_left (hF i a) ((P i).lists.nonneg a)
      rwa [← sum_mul,(P i).lists.total,one_mul] at h
    _ ≤ _ := by
      rw [← hd F]
      unfold F
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      convert mul_le_mul_of_nonneg_left (bernoulli_history_product hs (f u) (hf u))
        (Real.rpow_nonneg (hq u) θ) using 1
      rw [mul_sum]
      exact sum_congr rfl fun A _ => mul_left_comm _ _ _

/-- Marginalization to an old sample, including signed test functions.
Independence first gives the atom lower bounds; normalization gives equality. -/
theorem history_restrict {D : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D) (f : Finset ℕ → ℝ) :
    (∑ A ∈ (ambient D).powerset, atomWeight (ambient D) A * f (A ∩ S)) =
      ∑ B ∈ S.powerset, atomWeight S B * f B := by
  have hi : ∀ A ∈ (ambient D).powerset, A ∩ S ∈ S.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  have hl : ∀ B ∈ S.powerset, atomWeight S B ≤
      ∑ A ∈ (ambient D).powerset with A ∩ S = B, atomWeight (ambient D) A := by
    intro B hB
    have h := fresh_trial (ρ := atomWeight S B) (empty_subset _) hs (disjoint_empty_left _)
      (fun _ => True) (fun A => A ∩ S = B) (by
        intro _ _ _
        refine ⟨{B},singleton_subset_iff.mpr hB,by simp,?_⟩
        intro A _ _ ha
        exact mem_singleton.mp ha)
    rw [sum_filter]
    unfold logProb at h
    simp only [ite_true,atomWeight_total,mul_one] at h
    refine h.trans (le_of_eq (sum_congr rfl fun A _ => ?_))
    by_cases e : A ∩ S = B <;> simp [e]
  have he := (sum_eq_sum_iff_of_le hl).mp (by
    rw [sum_fiberwise_of_maps_to hi,atomWeight_total,atomWeight_total])
  rw [← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl fun B hB => ?_
  rw [he B hB,sum_mul]
  exact sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]

/-- Disintegrate by uniformly ordering the selected labels in each cell.
The multiplicity is the number of lists over a sample, typically ∏ n_l!.
This criterion only checks the fibers and individual ordered atom weights. -/
theorem historyDisintegration_of_orderings {I : Type} [Fintype I] {D : ℝ} {S : Finset ℕ}
    {counts : HistoryLaw I} {P : I → HistoryBatch L μ G}
    (hs : S ⊆ ambient D) (hS : ∀ i a, (P i).sample a ⊆ S)
    (mult : Finset ℕ → ℕ) (hm : ∀ B ∈ S.powerset, 0 < mult B)
    (hcard : ∀ B ∈ S.powerset,
      (univ.filter fun z : (i : I) × (P i).A => (P z.1).sample z.2 = B).card = mult B)
    (hw : ∀ i a, counts.mass i * (P i).lists.mass a =
       atomWeight S ((P i).sample a) / mult ((P i).sample a)) :
    historyDisintegration D S counts P := by
  intro f
  let b (z : (i : I) × (P i).A) := (P z.1).sample z.2
  have hi : ∀ z ∈ univ, b z ∈ S.powerset := fun z _ => mem_powerset.mpr (hS z.1 z.2)
  rw [history_restrict hs]
  calc
    _ = ∑ z, atomWeight S (b z) / mult (b z) * f (b z) := by
      rw [← sum_fiberwise_of_maps_to hi]
      refine sum_congr rfl fun B hB => ?_
      have hc : (univ.filter fun z => b z = B).card = mult B := hcard B hB
      have hm' : (0:ℝ) < mult B := by exact_mod_cast hm B hB
      calc
        _ = ∑ _z ∈ univ.filter (fun z => b z = B), atomWeight S B / mult B * f B := by
          rw [sum_const,hc,nsmul_eq_mul]
          field_simp
        _ = _ := sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_assoc,hw i a]

def GridMarkLaw.historyLabel (μ : GridMarkLaw k) (n : ℕ) : HistoryLaw (Fin k → Bool) :=
  ⟨μ.mass n,μ.nonneg n,μ.total n⟩

theorem historyPhi_nonneg (r : HistoryLaw Z) (R : Z → Z → Prop) (θ : ℝ) :
    0 ≤ historyPhi r R θ := by
  refine sum_nonneg fun x _ => mul_nonneg (r.nonneg x) (Real.rpow_nonneg ?_ _)
  exact sum_nonneg fun y _ => by split <;> [exact r.nonneg y;exact le_rfl]

/-- The global histories have per-label tests and pivot prices, independent
of counts. A non-jump test says that the difference is in the prior span.
Outside the support the value of hist has no mathematical effect.
One may use any existing history there, with no additional price. -/
def historyCover (P : HistoryBatch L μ G) (q : H → ℝ)
    (R : H → ℕ → (Fin k → Bool) → (Fin k → Bool) → Prop) : Prop :=
  ∃ j : P.H ↪ H, (∀ u, P.q u ≤ q (j u)) ∧
    ∀ a x y, 0 < P.marks.mass x → 0 < P.marks.mass y →
      ∀ n : ↥(P.sample a), R (j (P.hist x y)) n.val (P.chart a x n) (P.chart a y n)

theorem historyCover_bound (P : HistoryBatch L μ G) (q : H → ℝ) (hq : ∀ u, 0 ≤ q u)
    (R : H → ℕ → (Fin k → Bool) → (Fin k → Bool) → Prop) {θ : ℝ} (hθ : 0 ≤ θ)
    (hp : P.good) (h : historyCover P q R) (a : P.A) :
    P.cost θ ≤ ∑ u, (q u)^θ * ∏ n ∈ P.sample a,
      historyPhi (μ.historyLabel n) (R u n) θ := by
  obtain ⟨j,hj,hr⟩ := h
  rw [HistoryBatch.cost,ite_eq_left hp]
  have hm (x : P.X) :
      P.marks.mass x = ∏ n : ↥(P.sample a), (μ.historyLabel n.val).mass (P.chart a x n) :=
    P.transport a x
  refine (historyCost_le_product_support P.marks P.hist (P.chart a)
    (fun n : ↥(P.sample a) => μ.historyLabel n.val) hm P.q P.q0
    (fun u n => R (j u) n.val) (hr a) hθ).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image j)) fun u _ _ => mul_nonneg (Real.rpow_nonneg (hq u) _)
      (prod_nonneg fun _ _ => historyPhi_nonneg _ _ _))
  rw [sum_image j.injective.injOn]
  refine sum_le_sum fun u _ => ?_
  rw [← prod_attach (P.sample a),attach_eq_univ]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (P.q0 u) (hj u) hθ)
    (prod_nonneg fun n _ => historyPhi_nonneg (μ.historyLabel n.val) (R (j u) n.val) θ)

/-- End of the probabilistic summation. The remaining exponent is
deterministic, with jump times in q and cell entropy in Φ. -/
theorem markedMoment_le_history_exponent {I : Type} [Fintype I] {D θ : ℝ} {S : Finset ℕ}
    {counts : HistoryLaw I} {P : I → HistoryBatch L μ G}
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hs : S ⊆ ambient D) (hd : historyDisintegration D S counts P)
    (hS : ∀ i a, (P i).sample a ⊆ S)
    (q : H → ℝ) (hq : ∀ u, 0 ≤ q u)
    (R : H → ℕ → (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hc : ∀ i, (P i).good → historyCover (P i) q R) :
    (∑ A ∈ (ambient D).powerset, if G (A ∩ S) then
      atomWeight (ambient D) A * markedMoment L μ (A ∩ S) θ else 0) ≤
      ∑ u, (q u)^θ * Real.exp
        (∑ n ∈ S, (historyPhi (μ.historyLabel n) (R u n) θ - 1) / n) :=
  (markedMoment_history_bound hθ hθ' hd).trans
    (history_average_le_exp hs hd q hq (fun u n => historyPhi (μ.historyLabel n) (R u n) θ)
      (fun _ _ _ => historyPhi_nonneg _ _ _)
      (fun i hi => historyCover_bound (P i) q hq R hθ.le hi (hc i hi)) hS)

theorem gridHistories_of_exponent {I : Type} [Fintype I] {D δ C θ : ℝ} {S : Finset ℕ}
    {N : Fin (k-1) → ℕ} {counts : HistoryLaw I} {P : I → HistoryBatch L μ G}
    (hθ : 0 ≤ θ) (he : logProb D (fun A => ¬ G (A ∩ S)) ≤ δ/2)
    (hb : ∀ B ⊆ S, G B → ∀ x ∈ markedSupport L μ B, boundedBox N x)
    (hs : S ⊆ ambient D) (hd : historyDisintegration D S counts P)
    (hS : ∀ i a, (P i).sample a ⊆ S)
    (q : H → ℝ) (hq : ∀ u, 0 ≤ q u)
    (R : H → ℕ → (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hc : ∀ i, (P i).good → historyCover (P i) q R)
    (hexp : (∑ u, (q u)^θ * Real.exp
        (∑ n ∈ S, (historyPhi (μ.historyLabel n) (R u n) θ - 1) / n))
        ≤ (δ/4) * (C / gridVolume N)^θ) :
    gridHistories L N D δ C θ S :=
  ⟨G,μ,I,inferInstance,counts,P,he,hb,hd,
    (history_average_le_exp hs hd q hq (fun u n => historyPhi (μ.historyLabel n) (R u n) θ)
      (fun _ _ _ => historyPhi_nonneg _ _ _)
      (fun i hi => historyCover_bound (P i) q hq R hθ hi (hc i hi)) hS).trans hexp⟩

/-- A genuine history with no pivot pays the unit price. -/
theorem pivotControl_one (w : HistoryLaw A) (E : A → Prop) : pivotControl w E 1 := by
  refine ⟨A,id,1,1,zero_lt_one,zero_le_one,by norm_num,fun _ _ _ _ h => h,?_⟩
  intro a _
  refine ⟨{a},by simp,?_⟩
  intro b hb
  rw [mem_singleton.mp hb]
  simp

/-- The sample weights on a union of whole cells factor into a common
constant and a product of odds. The exclusion of label 1 is essential. -/
theorem history_odds {S B : Finset ℕ} (hs : ∀ n ∈ S, 1 < n) (hb : B ⊆ S) :
    atomWeight S B = (∏ n ∈ S, (1-(1:ℝ)/n)) * ∏ n ∈ B, ((n : ℝ)-1)⁻¹ := by
  unfold atomWeight
  rw [← prod_sdiff hb,mul_assoc,← prod_mul_distrib,mul_comm]
  congr 1
  refine prod_congr rfl fun n hn => ?_
  have hn' : (1:ℝ) < n := Nat.one_lt_cast.mpr (hs n (hb hn))
  have hn0 := (zero_lt_one.trans hn').ne'
  have hn1 := (sub_pos.mpr hn').ne'
  field_simp

/-- Under uniform ordering at fixed counts all lists carry the same
multiplicative normalization. The outside factor is then common on each
fiber, as required for the comparison in pivotControl_of_pools. -/
theorem history_outside_weight {O : Type} {S : Finset ℕ} (hs : ∀ n ∈ S, 1 < n)
    (w : HistoryLaw A) (sample : A → Finset ℕ) (hS : ∀ a, sample a ⊆ S)
    (outside : A → O) (rest : O → Finset ℕ)
    (pos : A → P → ℕ) (hi : ∀ a, Function.Injective (pos a))
    (hd : ∀ a, Disjoint (rest (outside a)) (univ.image (pos a)))
    (he : ∀ a, sample a = rest (outside a) ∪ univ.image (pos a))
    {t : ℝ} (ht : 0 ≤ t) (hw : ∀ a, w.mass a = t * atomWeight S (sample a)) :
    ∃ c : O → ℝ, (∀ o, 0 ≤ c o) ∧ ∀ a,
      w.mass a = c (outside a) * ∏ p, ((pos a p : ℝ) - 1)⁻¹ := by
  let factor := ∏ n ∈ S, (1-(1:ℝ)/n)
  let base (o : O) := (t * factor) * ∏ n ∈ rest o, ((n : ℝ) - 1)⁻¹
  refine ⟨fun o => max 0 (base o),fun _ => le_max_left _ _,?_⟩
  intro a
  have hn : 0 ≤ base (outside a) := by
    refine mul_nonneg (mul_nonneg ht (prod_nonneg fun n h => ?_))
      (prod_nonneg fun n h => ?_)
    · have h1 : (1:ℝ) ≤ n := (Nat.one_lt_cast.mpr (hs n h)).le
      have hn := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h1
      exact sub_nonneg.mpr (by simpa using hn)
    · have hns : n ∈ S := hS a (by rw [he]; exact mem_union_left _ h)
      exact inv_nonneg.mpr (sub_nonneg.mpr (Nat.one_lt_cast.mpr (hs n hns)).le)
  change w.mass a = max 0 (base (outside a)) * _
  rw [max_eq_right hn,hw,history_odds hs (hS a),he,prod_union (hd a),prod_image (hi a).injOn]
  unfold base factor
  simp only [mul_assoc]

end
end Rigidity
