import Rigidity.PressLocal

/-! A finite-mixture proof of the entropy tangent inequality. It also
shows that no attainable class is missing at a maximum. -/
namespace Rigidity
open Real Finset Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [Fintype X] {Q : X → X → Prop} {μ a : X → ℝ} {u : ℝ}

def pressMix (μ a : X → ℝ) (u : ℝ) (x : X) := u*μ x+(1-u)*a x

theorem pressMix_prob (hμ : μ ∈ probVectors X) (ha : a ∈ probVectors X)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : pressMix μ a u ∈ probVectors X :=
  probVectors_convex X hμ ha hu.1.le (sub_nonneg.mpr hu.2.le) (by ring)

theorem pressMix_mass (μ a : X → ℝ) (Q : X → X → Prop) (x : X) (u : ℝ) :
    blockMass (pressMix μ a u) Q x =
    u * blockMass μ Q x + (1-u) * blockMass a Q x := by
  unfold blockMass
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp [pressMix]

theorem pressMix_eq (μ a : X → ℝ) (Q : X → X → Prop) (u : ℝ) :
    partitionEntropy (pressMix μ a u) Q =
    u*(partitionEntropy μ Q + pressKL μ (pressMix μ a u) Q) +
    (1-u)*(partitionEntropy a Q + pressKL a (pressMix μ a u) Q) := by
  unfold partitionEntropy pressKL
  simp only [←sum_neg_distrib,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold pressMix
  ring

theorem pressMix_nonneg (hμ : μ ∈ probVectors X) (ha : a ∈ probVectors X)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (h : Equivalence Q) :
    0 ≤ pressKL μ (pressMix μ a u) Q ∧ 0 ≤ pressKL a (pressMix μ a u) Q := by
  have he := pressMix_prob hμ ha hu
  refine ⟨pressKL_nonneg hμ he h ?_,pressKL_nonneg ha he h ?_⟩
  · intro x hx
    rw [pressMix_mass]
    exact add_pos_of_pos_of_nonneg (mul_pos hu.1 (pressBlock_pos hμ.1 h hx))
      (mul_nonneg (sub_nonneg.mpr hu.2.le) (pressBlock_nonneg ha.1 Q x))
  · intro x hx
    rw [pressMix_mass]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu.1.le (pressBlock_nonneg hμ.1 Q x))
      (mul_pos (sub_pos.mpr hu.2) (pressBlock_pos ha.1 h hx))

theorem pressKL_tendsto (h : ∀ x, μ x ≠ 0 → 0 < blockMass a Q x) :
    Tendsto (fun u => pressKL μ (pressMix μ a u) Q) (𝓝 0) (𝓝 (pressKL μ a Q)) := by
  unfold pressKL
  apply tendsto_finsetSum
  intro x _
  by_cases hx : μ x = 0
  · simp [hx]
  have hh : Continuous (fun u => blockMass (pressMix μ a u) Q x) := by
    simp_rw [pressMix_mass]
    fun_prop
  have hm : Tendsto (fun u => blockMass (pressMix μ a u) Q x) (𝓝 0)
      (𝓝 (blockMass a Q x)) := by simpa [pressMix_mass] using hh.tendsto 0
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hm.log (h x hx).ne'))


theorem pressKL_support (hμ : μ ∈ probVectors X) (ha : a ∈ probVectors X)
    (h : Equivalence Q) {M : ℝ}
    (hm : ∀ u ∈ Set.Ioo (0 : ℝ) 1, pressKL μ (pressMix μ a u) Q ≤ M)
    (x) (hx : μ x ≠ 0) : 0 < blockMass a Q x := by
  by_contra hn
  have he := le_antisymm (not_lt.mp hn) (pressBlock_nonneg ha.1 Q x)
  let E := -((7/5)*M+1)/blockMass μ Q x
  have he' : E*blockMass μ Q x = -((7/5)*M+1) :=
    div_mul_cancel₀ _ (pressBlock_pos hμ.1 h hx).ne'
  have g (u) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : pressG E*(u*blockMass μ Q x) ≤ -1 := by
    have hν := pressMix_prob hμ ha hu
    have hp (z) (hz : μ z ≠ 0) : 0 < pressMixed (pressMix μ a u) Q z := by
      change 0 < blockMass _ Q z
      rw [pressMix_mass]
      exact add_pos_of_pos_of_nonneg (mul_pos hu.1 (pressBlock_pos hμ.1 h hz))
        (mul_nonneg (sub_nonneg.mpr hu.2.le) (pressBlock_nonneg ha.1 Q z))
    have e := pressGibbsEvent hμ h Q hν.1 hν.2.le
      (fun _ _ p _ q => h.trans p (h.symm q)) hp x E
      (fun _ _ p => ⟨fun a => h.trans a (h.symm p),fun a => h.trans a p⟩)
    change pressG E*blockMass (pressMix μ a u) Q x ≤
      (7/5)*pressKL μ (pressMix μ a u) Q + E*blockMass μ Q x at e
    rw [he',pressMix_mass,he,mul_zero,add_zero] at e
    linarith only [e,hm u hu]
  have hf : Continuous (fun u : ℝ => pressG E*(u*blockMass μ Q x)) := by fun_prop
  have hc : pressG E*(0*blockMass μ Q x) ≤ -1 := by
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hf.tendsto 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu hu'
    exact g u ⟨hu,hu'⟩
  norm_num at hc

variable {k n : ℕ} {L : SplitRows k} {p : Prices k} (C : PressCuts p)
  {U : Finset (Slot k)} {q w : BitColumn k → ℝ}

theorem pressMix_law (hq : q ∈ splitLaws L n) (hw : w ∈ splitLaws L n)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pressMix q w u ∈ splitLaws L n :=
  ⟨pressMix_prob hq.1 hw.1 hu,fun x hx => by simp [pressMix,hq.2 x hx,hw.2 x hx]⟩

def PressCuts.infoCost (L : SplitRows k) (U : Finset (Slot k))
    (q w : BitColumn k → ℝ) :=
  ∑ i, C.w i * pressKL q w (pressLetters L (C.mask i ∩ U))


theorem pressMix_optimal (hq : q ∈ splitLaws L n) (hw : w ∈ splitLaws L n)
    {t : ℝ} (h : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t w)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    C.infoCost L U q (pressMix q w u) ≤ C.objective L U t w - C.objective L U t q := by
  have he : C.score L U (pressMix q w u) =
      u*(C.score L U q+C.infoCost L U q (pressMix q w u)) +
      (1-u)*(C.score L U w+C.infoCost L U w (pressMix q w u)) := by
    simp only [PressCuts.score,PressCuts.infoCost,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pressMix_eq]
    ring
  have hn : 0 ≤ C.infoCost L U w (pressMix q w u) :=
    sum_nonneg fun i _ => mul_nonneg (C.pos _)
      (pressMix_nonneg hq.1 hw.1 hu (pressLetters_equiv L _)).2
  have hg := h _ (pressMix_law hq hw hu)
  unfold PressCuts.objective pressZero at hg ⊢
  rw [he,pressMix_mass] at hg
  apply le_of_mul_le_mul_left _ hu.1
  linarith only [hg,mul_nonneg (sub_nonneg.mpr hu.2.le) hn]

theorem pressMix_min (hq : q ∈ splitLaws L n) (hw : w ∈ splitLaws L n)
    {t : ℝ} (h : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t w)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {j : Slot k} (hj : ∀ i ∈ U, C.order j ≤ C.order i) :
    p j * pressKL q (pressMix q w u) (pressLetters L U) ≤
      C.objective L U t w - C.objective L U t q := by
  apply le_trans _ (pressMix_optimal C hq hw h hu)
  rw [←C.recover j,sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  next e =>
    have hs : U ⊆ C.mask i := fun v hv => mem_filter.mpr ⟨mem_univ _,e.trans (hj v hv)⟩
    rw [inter_eq_right.mpr hs]
  next =>
    rw [zero_mul]
    exact mul_nonneg (C.pos _) (pressMix_nonneg hq.1 hw.1 hu (pressLetters_equiv L _)).1

theorem pressBest_gap (hq : q ∈ splitLaws L n) (hw : w ∈ splitLaws L n)
    {t : ℝ} (h : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t w)
    (hp : ∀ i, 0 < p i) (ht : pressFloor p U t) :
    pressReference L U q w ∧ (7/5)*t * pressKL q w (pressLetters L U) ≤
      C.objective L U t w - C.objective L U t q := by
  by_cases he : U.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_min_image _ C.order he
    have hh (u) (hu : u ∈ Set.Ioo (0 : ℝ) 1) := pressMix_min C hq hw h hu hm
    have hs := pressKL_support hq.1 hw.1 (pressLetters_equiv L U)
      (M := (C.objective L U t w - C.objective L U t q)/p j)
      (fun u hu => (le_div_iff₀' (hp j)).mpr (hh u hu))
    refine ⟨⟨hw.1,hs⟩,?_⟩
    apply le_trans (mul_le_mul_of_nonneg_right (ht.2 j hj)
      (pressKL_nonneg hq.1 hw.1 (pressLetters_equiv L U) hs))
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      ((tendsto_const_nhds (x := p j)).mul (pressKL_tendsto hs)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu hu'
    exact hh u ⟨hu,hu'⟩
  have hu := not_nonempty_iff_eq_empty.mp he
  refine ⟨⟨hw.1,fun x _ => ?_⟩,?_⟩
  · simp [hu,blockMass,pressLetters,hw.1.2]
  have hz : pressKL q w (pressLetters L U) = 0 := by
    simp [hu,pressKL,blockMass,pressLetters,hq.1.2,hw.1.2]
  rw [hz,mul_zero]
  exact sub_nonneg.mpr (h q hq)


theorem pressObjective_continuous (L : SplitRows k) (U : Finset (Slot k)) (t : ℝ) :
    Continuous (C.objective L U t) := by
  apply Continuous.add
  · exact continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (partitionEntropy_continuous (pressLetters_equiv L _))
  apply Continuous.const_mul
  unfold pressZero blockMass
  simp_rw [←sum_filter]
  fun_prop

theorem pressBest_exists (L : SplitRows k) (n : ℕ) :
    ∃ a : Finset (Slot k) → ℝ → BitColumn k → ℝ,
      (∀ U t, a U t ∈ splitLaws L n) ∧
      (∀ U, pressPiece L U → ∀ t, pressFloor p U t →
        ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) := by
  have h (U : Finset (Slot k)) (t : ℝ) := (splitLaws_compact L n).exists_isMaxOn
    (splitLaws_nonempty L n) (pressObjective_continuous C L U t).continuousOn
  choose a ha hb using h
  exact ⟨a,ha,fun U _ t _ _ hv => hb U t hv⟩

theorem pressOpt_tangent (hp : ∀ i, 0 < p i)
    (a : Finset (Slot k) → ℝ → BitColumn k → ℝ)
    (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
      ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ U, pressPiece L U → ∀ t, pressFloor p U t →
      ∀ μ ∈ splitLaws L n, pressReference L U μ (a U t)) ∧
    (∀ U, pressPiece L U → ∀ t, pressFloor p U t → ∀ μ ∈ splitLaws L n,
      (7/5)*t*pressKL μ (a U t) (pressLetters L U) ≤
        C.objective L U t (a U t) - C.objective L U t μ) := by
  exact ⟨fun U hU t ht _ hμ =>
      (pressBest_gap C hμ (legal U t) (best U hU t ht) hp ht).1,
    fun U hU t ht _ hμ =>
      (pressBest_gap C hμ (legal U t) (best U hU t ht) hp ht).2⟩

end
end Rigidity
