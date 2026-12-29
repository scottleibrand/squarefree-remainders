import Rigidity.PressLinear
import Rigidity.PressBudget

/-! Subtrees of the canonical history. An unsplit subtree may still
contain labels from later stages. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {V : RowSpace k} {n : ℕ} {p : Prices k}
  {U : Finset (Slot k)} {μ : BitColumn k → ℝ} {i : Slot k}

def pressPiece (L : SplitRows k) (U : Finset (Slot k)) : Prop :=
  ∃ (d : ℕ) (u : Fin k), U = pressBelow L d u

def pressVacant (n : ℕ) (U : Finset (Slot k)) := ∀ i ∈ U, n ≤ i.val

def pressMissing (L : SplitRows k) (V : RowSpace k) (U : Finset (Slot k)) :=
  ∃ i ∈ U, pressCommon L V univ i ≠ V

def pressBranch (L : SplitRows k) (i : Slot k) := insert i (pressDesc L i)

theorem pressPiece_child (L : SplitRows k) (i : Slot k) (d : Bool) :
    pressPiece L (pressChild L i d) :=
  ⟨i.val+1,if d then L.right i else L.left i,rfl⟩

theorem pressPiece_univ (L : SplitRows k) (u : Fin k) : pressPiece L univ :=
  ⟨0,u,by ext; simp [pressBelow]⟩

private theorem pressPiece_aux (h : canonicalRows L) (d : ℕ) (u : Fin k) :
    pressVacant n (pressBelow L d u) ∨
      ∃ i : Slot k, i.val < n ∧ pressBelow L d u = pressBranch L i := by
  by_cases hk : d < k-1
  · let i : Slot k := ⟨d,hk⟩
    by_cases hv : i.val < n
    · by_cases hi : i ∈ pressBelow L i.val u
      · exact Or.inr ⟨i,hv,pressFork L i u hi⟩
      rw [pressPass L h i u hi]
      exact pressPiece_aux h (d+1) u
    exact Or.inl (fun _ hj => (not_lt.mp hv).trans (mem_filter.mp hj).2.1)
  exact Or.inl (fun j hj =>
    ((not_lt.mp hk).not_gt (((mem_filter.mp hj).2.1).trans_lt j.isLt)).elim)
termination_by k-1-d

theorem pressPiece_cases (h : canonicalRows L) (hu : pressPiece L U) :
    pressVacant n U ∨ ∃ i : Slot k, i.val < n ∧ U = pressBranch L i := by
  obtain ⟨d,u,rfl⟩ := hu
  exact pressPiece_aux h d u

theorem pressChild_sub (L : SplitRows k) (i : Slot k) (d : Bool) :
    pressChild L i d ⊂ pressBranch L i := by
  refine ⟨fun j hj => mem_insert_of_mem (show j ∈ pressDesc L i from
    (pressDesc_iff _ _ _).mpr ((pressChild_mem _ _ _ _).mp hj).1),fun h => ?_⟩
  exact lt_irrefl i ((pressChild_mem L i i d).mp (h (mem_insert_self ..))).1.1

theorem pressVacant_mask (hv : pressVacant n U) (h : V ≤ rowSpace L n) :
    pressMask L V U = V := by
  refine le_antisymm (fun _ hx => hx.1) fun x hx => ⟨hx,fun j hj => ?_⟩
  exact h hx j (hv _ hj)

theorem pressBranch_vacant {i : Slot k} (h : n ≤ i.val) :
    pressVacant n (pressBranch L i) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact h
  exact h.trans ((pressDesc_iff L _ _).mp hj).1.le

theorem pressVacant_full (hv : pressVacant n U) (h : V ≤ rowSpace L n) :
    ¬pressMissing L V U := by
  rintro ⟨i,hi,hne⟩
  have he (d : Bool) : pressVacant n (pressChild L i d) :=
    fun j hj => (hv i hi).trans ((pressChild_mem L i _ d).mp hj).1.1.le
  exact hne (by simp [pressCommon,pressVacant_mask (he _) h])

theorem pressVacant_zero (hv : pressVacant n U) (hμ : μ ∈ splitLaws L n) :
    pressZero L U μ = 1 := by
  rw [←hμ.1.2]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : μ x = 0
  · simp [e]
  have hx : liftBits x ∈ rowSpace L n := by_contra fun t => e (hμ.2 x t)
  refine ite_eq_left ?_
  intro j hj
  rw [splitLetter,splitLetter,hx j (hv _ hj)]
  simp [pressBlack,liftBits]

def PressCuts.score (C : PressCuts p) (L : SplitRows k) (U : Finset (Slot k))
    (a : BitColumn k → ℝ) :=
  ∑ i, C.w i * partitionEntropy a (pressLetters L (C.mask i ∩ U))

theorem pressScore_univ (C : PressCuts p) (L : SplitRows k) (μ : BitColumn k → ℝ) :
    C.score L univ μ = C.base L μ := by simp [PressCuts.score,PressCuts.base]

theorem pressVacant_score (C : PressCuts p) (hv : pressVacant n U) (hμ : μ ∈ splitLaws L n) :
    C.score L U μ = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [←pressEntropy_letters L (V := rowSpace L n) _
    (fun x hx => by_contra fun t => hx (hμ.2 x t))]
  have hs : pressVacant n (C.mask i ∩ U) := fun j hj => hv _ (mem_inter.mp hj).2
  rw [pressVacant_mask hs le_rfl]
  have hm (x) (hx : μ x ≠ 0) : liftBits x ∈ rowSpace L n := by_contra fun t => hx (hμ.2 x t)
  have hz : pressEntropy μ (rowSpace L n) = 0 := pressEntropy_const μ hμ.1.2
    (fun x hx y hy => (rowSpace L n).sub_mem (hm _ hx) (hm _ hy))
  rw [hz,mul_zero]


theorem pressCommon_monotone (he : pressCommon L V univ i = V) (s : Finset (Slot k)) :
    pressCommon L V s i = V := by
  refine le_antisymm (sup_le (fun _ hx => hx.1) (fun _ hx => hx.1)) (he.ge.trans ?_)
  exact sup_le_sup (fun x hx => ⟨hx.1,fun j hj => hx.2 j
    (mem_inter.mpr ⟨mem_univ _,(mem_inter.mp hj).2⟩)⟩)
    (fun x hx => ⟨hx.1,fun j hj => hx.2 j
      (mem_inter.mpr ⟨mem_univ _,(mem_inter.mp hj).2⟩)⟩)

theorem pressFull_actual (hc : canonicalRows L) (hu : pressPiece L U)
    (h : ¬pressMissing L V U) (hμ : μ ∈ probVectors (BitColumn k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (C : PressCuts p) :
    ∑ i ∈ U, C.actual L V μ i = C.score L U μ := by
  obtain ⟨d,u,rfl⟩ := hu
  have eq (j) : (∑ i ∈ pressBelow L d u,
      (pressDelta L V μ (C.mask j) i - pressMI L V μ (C.mask j) i)) =
      partitionEntropy μ (pressLetters L (C.mask j ∩ pressBelow L d u)) := by
    have hd := pressDelta_balance L V μ (C.mask j) hc hμ.2 hs d u
    rw [pressEntropy_letters L _ hs] at hd
    rw [←hd]
    refine sum_congr rfl fun i hi => ?_
    have he : pressCommon L V univ i = V := by_contra fun hn => h ⟨i,hi,hn⟩
    have hz : pressEntropy μ V = 0 := pressEntropy_const μ hμ.2
      (fun x hx y hy => V.sub_mem (hs _ hx) (hs _ hy))
    rw [pressCommon_monotone he,hz,sub_zero]
  unfold PressCuts.score
  simp_rw [←eq,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (pressFork_weighted L V μ i C hp).symm

theorem pressBranch_sum (f : Slot k → ℝ) (L : SplitRows k) (i : Slot k) :
    (∑ j ∈ pressBranch L i, f j) = f i +
      ((∑ j ∈ pressChild L i false, f j) + ∑ j ∈ pressChild L i true, f j) := by
  have hi : i ∉ pressDesc L i := fun h => lt_irrefl _ ((pressDesc_iff L i i).mp h).1
  rw [pressBranch,sum_insert hi,pressDesc,sum_union (pressDisjoint L i)]

theorem pressOnlyChild {d : Bool} (hv : pressVacant n (pressChild L i d))
    (h : V ≤ rowSpace L n) :
    pressCommon L V univ i = V := by
  refine le_antisymm (pressCommon_below L V i) ?_
  have e := pressVacant_mask hv h
  simp only [pressCommon,univ_inter]
  cases d
  · exact e.ge.trans le_sup_left
  exact e.ge.trans le_sup_right

theorem pressOnlyZero {d : Bool} (hv : pressVacant n (pressChild L i d))
    (hμ : μ ∈ splitLaws L n) :
    pressZero L (pressDesc L i) μ = pressZero L (pressChild L i false) μ *
      pressZero L (pressChild L i true) μ := by
  have h (x) (hx : μ x ≠ 0) : pressLetters L (pressChild L i d) (pressBlack k) x := by
    have hx' : liftBits x ∈ rowSpace L n := by_contra fun e => hx (hμ.2 _ e)
    intro j hj
    rw [splitLetter,splitLetter,hx' j (hv j hj)]
    simp [pressBlack,liftBits]
  have he : pressLetters L (pressDesc L i) =
      joint (pressLetters L (pressChild L i false)) (pressLetters L (pressChild L i true)) := by
    ext x y
    simp [joint,pressLetters,pressDesc]
    grind
  cases d
  · rw [pressVacant_zero hv hμ,one_mul]
    unfold pressZero
    rw [he]
    refine sum_congr rfl fun x _ => ?_
    by_cases e : μ x = 0
    · simp [e]
    simp [joint,h x e]
  rw [pressVacant_zero hv hμ,mul_one]
  unfold pressZero
  rw [he]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : μ x = 0
  · simp [e]
  simp [joint,h x e]

end
end Rigidity
