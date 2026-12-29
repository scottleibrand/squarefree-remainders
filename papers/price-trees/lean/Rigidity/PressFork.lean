import Rigidity.PressPolicy

/-! Quantitative comparison at a dependent fork. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {V : RowSpace k} {n : ℕ} {p : Prices k}
  {μ : BitColumn k → ℝ} {i : Slot k} {C : PressCuts p} (O : PressOpt L n C)

private theorem pressMissing_parent (hd : pressMissing L V (pressBranch L i))
    (he : ¬(pressMissing L V (pressChild L i false) ∨ pressMissing L V (pressChild L i true))) :
    pressCommon L V univ i ≠ V := by
  obtain ⟨j,hj,hne⟩ := hd
  rcases mem_insert.mp hj with rfl|hj
  · exact hne
  exact (he ((mem_union.mp hj).imp (fun h => ⟨j,h,hne⟩) (fun h => ⟨j,h,hne⟩))).elim

private theorem pressY_missing {U : Finset (Slot k)} (h : pressMissing L V U) (t : ℝ) :
    O.y V μ U t = pressZero L U μ := by simp [PressOpt.y,PressOpt.refLaw,h]

private theorem pressY_vacant {U : Finset (Slot k)} (h : pressVacant n U)
    (hμ : μ ∈ splitLaws L n) (V : RowSpace k) (t : ℝ) :
    O.y V μ U t = pressZero L U μ := by
  unfold PressOpt.y PressOpt.refLaw
  split
  · rfl
  rw [pressVacant_zero h (O.legal _ _),pressVacant_zero h hμ]

private theorem pressY_pair (hh : PressSection L n V) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hd : pressMissing L V (pressChild L i false) ∨ pressMissing L V (pressChild L i true))
    (he : ¬(O.X (pressChild L i false) (p i) ≤ 1/2 ∧ O.X (pressChild L i true) (p i) ≤ 1/2)) :
    pressZero L (pressDesc L i) μ =
      O.y V μ (pressChild L i false) (p i) * O.y V μ (pressChild L i true) (p i) := by
  by_cases h : pressVacant n (pressChild L i false)
  · have hm := hd.resolve_left (pressVacant_full h hh.upper)
    rw [pressOnlyZero h hμ,pressY_vacant O h hμ,pressY_missing O hm]
  have h' : pressVacant n (pressChild L i true) := by
    by_contra ht
    exact he ⟨O.half hpos hh.tree (pressPiece_child L i _) (pressChild_floor hp i _) h,
      O.half hpos hh.tree (pressPiece_child L i _) (pressChild_floor hp i _) ht⟩
  have hm := hd.resolve_right (pressVacant_full h' hh.upper)
  rw [pressOnlyZero h' hμ,pressY_vacant O h' hμ,pressY_missing O hm]


theorem PressOpt.gain (hh : PressSection L n V) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) (hd : pressMissing L V (pressBranch L i))
    {E : ℝ} (hE : 0 ≤ pressG E) :
    let A := pressChild L i false
    let B := pressChild L i true
    pressFactor (pressMissing L V A) (pressMissing L V B)
      (O.X A (p i)) (O.X B (p i)) E (pressG E) *
      O.y V μ A (p i) * O.y V μ B (p i) ≤
    (7/5)*(O.charge V μ A (p i) + O.charge V μ B (p i) + pressMI L V μ univ i) +
      E * pressZero L (pressDesc L i) μ := by
  have ha := O.refLaw_ref (pressPiece_child L i false) (pressChild_floor hp i false) hμ V
  have hb := O.refLaw_ref (pressPiece_child L i true) (pressChild_floor hp i true) hμ V
  have g (τ : ℝ) := pressLinear_scaled L V i hμ.1 hs ha hb (τ := τ) hE
  dsimp [pressFactor]
  split
  next he =>
    split
    · have e := g (τ := 1) (by rw [one_mul]; exact pressAtom_bound _ _ _ ha.1)
      rw [one_mul] at e
      exact e
    next hl =>
      rw [pressY_pair O hh hp hpos hμ he hl,mul_assoc]
      apply le_add_of_nonneg_left
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
        (O.charge_pos (pressPiece_child _ _ _) (pressChild_floor hp _ _) hμ V)
        (O.charge_pos (pressPiece_child _ _ _) (pressChild_floor hp _ _) hμ V))
        (pressMI_nonneg hμ.1.1 _ _))
  next he =>
    apply g (τ := 3/2)
    have h := O.atom (pressChild L i false) (pressPiece_child _ _ _) _ (pressChild_floor hp i _)
      (pressOuter L V i) le_sup_left (pressOuter_proper L V i hh (pressMissing_parent hd he))
    rw [refLaw,ite_eq_right (not_or.mp he).1,pressAtom]
    linarith


theorem PressOpt.forkCost (hh : PressSection L n V) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) (hd : pressMissing L V (pressBranch L i))
    (ih : ∀ d, O.bound V μ (pressChild L i d) (p i))
    {z s : ℝ} (hz : 0 ≤ z) (hu : z ≤ log 2 / (7/5))
    (hs' : 0 ≤ s) (ht : s ≤ 28/100) :
    let A := pressChild L i false
    let B := pressChild L i true
    p i * ((pressD z+(s+28/1000)*pressR z) * O.X A (p i) * O.X B (p i)) ≤
      O.deficit V μ A (p i) + O.deficit V μ B (p i) + C.loss L V μ i +
      p i * pressD (z-s) * pressZero L (pressDesc L i) μ := by
  have cr (d) := O.credit hh hpos (pressPiece_child L i d) (pressChild_floor hp i d)
    (hpos i) hμ (ih d)
  have h := pressBudget (cr false) (cr true) hz hu hs' ht
  have e := O.gain hh hp hpos hμ hs hd (pressCosts hz hu hs' ht).2.2.1
  dsimp only at h e ⊢
  apply le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add_right e _)) (hpos i).le)
  have hl := pressLoss_minimum L V μ i C hμ.1.1 hp
  unfold spare
  simp only [mul_add,mul_sub,mul_div_cancel₀ _ (hpos i).ne']
  linarith only [hl]


theorem pressLocal_pay (hc : canonicalRows L) (hp : ∀ i, 0 < p i)
    (hμ : μ ∈ splitLaws L n) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (h : pressLocalUpper k) (i : Slot k) (t s : ℝ) :
    p i * pressIncrement L V μ i + (pressReward t - p i*s)*pressZero L (pressBranch L i) μ ≤
    pressReward (p i)*(pressZero L (pressChild L i false) μ +
      pressZero L (pressChild L i true) μ) -
    p i*pressD (pressReward t / p i-s)*pressZero L (pressDesc L i) μ := by
  have g := mul_le_mul_of_nonneg_left (h L hc μ hμ.1 i (pressReward t / p i-s)) (hp i).le
  rw [mul_add,←mul_assoc,mul_sub (p i) (_ / _),mul_div_cancel₀ _ (hp i).ne'] at g
  rw [pressIncrement,pressEntropy_letters L _ hs,pressEntropy_letters L _ hs]
  unfold pressBranch at *
  unfold pressReward at g ⊢
  linarith only [g]

theorem PressOpt.reserve (hh : PressSection L n V) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) (hl : pressLocalUpper k)
    (hi : i.val < n) (hd : pressMissing L V (pressBranch L i))
    (ih : ∀ d, O.bound V μ (pressChild L i d) (p i))
    {t : ℝ} (ht : pressFloor p (pressBranch L i) t)
    {s : ℝ} (hs' : 0 ≤ s) (hu : s ≤ 28/100) :
    p i*((28/1000)*O.X (pressBranch L i) t +
      s*(O.X (pressBranch L i) t - pressZero L (pressBranch L i) μ)) ≤
    O.deficit V μ (pressBranch L i) t := by
  have ht' := ht.2 i (mem_insert_self ..)
  have hz := pressZ_ratio (hpos i) ht.1 ht'
  have g := O.forkCost hh hp hpos hμ hs hd ih hz.1 hz.2 hs' hu
  have e := O.lower i hi t ht.1 ht'
  have l := pressLocal_pay hh.tree hpos hμ hs hl i t s
  have u := mul_le_mul_of_nonneg_left (O.zero i hi t ht.1 ht')
    (show 0 ≤ p i * (s+28/1000) from mul_nonneg (hpos _).le (by positivity))
  dsimp only at g e u
  unfold deficit at g ⊢
  rw [pressBranch_sum,PressCuts.actual]
  unfold X P at g ⊢
  linarith only [e,l,g,u]

end
end Rigidity
