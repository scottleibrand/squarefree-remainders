import Rigidity.PressPieces

/-! Inputs concerning only the optimum on the unrestricted cube and
the local three-letter entropy bound. These statements contain no flag,
common quotient, or asserted pressure comparison. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {n : ℕ} {p : Prices k}
  {U : Finset (Slot k)} {μ : BitColumn k → ℝ} {i : Slot k}

def pressReward (t : ℝ) := log 2 * t

def PressCuts.objective (C : PressCuts p) (L : SplitRows k)
    (U : Finset (Slot k)) (t : ℝ) (a : BitColumn k → ℝ) :=
  C.score L U a + pressReward t * pressZero L U a

def pressFloor (p : Prices k) (U : Finset (Slot k)) (t : ℝ) :=
  0 ≤ t ∧ ∀ i ∈ U, (7/5)*t ≤ p i

def pressLocalUpper (k : ℕ) : Prop :=
  ∀ L : SplitRows k, canonicalRows L → ∀ μ ∈ probVectors (BitColumn k),
    ∀ (i : Slot k) (z : ℝ),
    partitionEntropy μ (pressLetters L (pressBranch L i)) -
      partitionEntropy μ (pressLetters L (pressDesc L i)) +
      z * pressZero L (pressBranch L i) μ ≤
      log 2 * (pressZero L (pressChild L i false) μ + pressZero L (pressChild L i true) μ) -
      pressD z * pressZero L (pressDesc L i) μ

structure PressOpt (L : SplitRows k) (n : ℕ) {p : Prices k} (C : PressCuts p) where
  a : Finset (Slot k) → ℝ → BitColumn k → ℝ
  legal : ∀ U t, a U t ∈ splitLaws L n
  best : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)
  ref : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
    ∀ μ ∈ splitLaws L n, pressReference L U μ (a U t)
  gap : ∀ U, pressPiece L U → ∀ t, pressFloor p U t → ∀ μ ∈ splitLaws L n,
    (7/5)*t*pressKL μ (a U t) (pressLetters L U) ≤
      C.objective L U t (a U t) - C.objective L U t μ
  atom : ∀ U, pressPiece L U → ∀ t, pressFloor p U t → ∀ W : RowSpace k,
    pressMask L ⊤ U ≤ W → ¬rowSpace L n ≤ W →
    blockMass (a U t) (sameCoset liftBits W) (pressBlack k) ≤ 2/3
  lower : ∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)
  zero : ∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))

def pressOptimizers (k : ℕ) : Prop :=
  ∀ L : SplitRows k, canonicalRows L → ∀ n : Fin k,
    ∀ p ∈ conePrices L, (∀ i, 0 < p i) → ∀ C : PressCuts p, Nonempty (PressOpt L n.val C)

variable {C : PressCuts p} (O : PressOpt L n C)
  {V : RowSpace k} {t : ℝ}

def PressOpt.X (U : Finset (Slot k)) (t : ℝ) := pressZero L U (O.a U t)
def PressOpt.P (U : Finset (Slot k)) (t : ℝ) := C.objective L U t (O.a U t)

def PressOpt.refLaw (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  if pressMissing L V U then μ else O.a U t

def PressOpt.charge (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  pressKL μ (O.refLaw V μ U t) (pressLetters L U)

def PressOpt.deficit (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  O.P U t - (∑ i ∈ U, C.actual L V μ i) - pressReward t * pressZero L U μ

def PressOpt.bound (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  if pressMissing L V U then
    ∀ s : ℝ, 0 ≤ s → s ≤ 28/100 →
      (7/5)*t*((28/1000)*O.X U t + s*(O.X U t - pressZero L U μ)) ≤
        O.deficit V μ U t
  else (7/5)*t * O.charge V μ U t ≤ O.deficit V μ U t

theorem PressOpt.refLaw_ref (hu : pressPiece L U) (ht : pressFloor p U t)
    (hμ : μ ∈ splitLaws L n) (V : RowSpace k) :
    pressReference L U μ (O.refLaw V μ U t) := by
  unfold refLaw
  split
  · exact pressSelf L U hμ.1
  exact O.ref _ hu _ ht _ hμ

theorem PressOpt.charge_pos (hu : pressPiece L U) (ht : pressFloor p U t)
    (hμ : μ ∈ splitLaws L n) (V : RowSpace k) :
    0 ≤ O.charge V μ U t := by
  have h := O.refLaw_ref hu ht hμ V
  exact pressKL_nonneg hμ.1 h.1 (pressLetters_equiv L U) h.2

theorem pressZ_ratio {x : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (le : (7/5)*t ≤ x) :
    0 ≤ pressReward t / x ∧ pressReward t / x ≤ log 2 / (7/5) := by
  have hh : 0 ≤ log 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg hh ht) hx.le,?_⟩
  rw [div_le_div_iff₀ hx (by norm_num)]
  unfold pressReward
  linarith [mul_le_mul_of_nonneg_left le hh]

theorem PressOpt.half (hp : ∀ i, 0 < p i) (hc : canonicalRows L)
    (hu : pressPiece L U) (ht : pressFloor p U t) (he : ¬pressVacant n U) :
    O.X U t ≤ 1/2 := by
  obtain ⟨j,hj,rfl⟩ := (pressPiece_cases hc hu).resolve_left he
  have le := ht.2 j (mem_insert_self ..)
  apply le_trans (O.zero j hj t ht.1 le)
  let z := pressReward t / p j
  have zle : z ≤ 1/2 := by
    unfold z
    linarith [(pressZ_ratio (hp j) ht.1 le).2, log_two_lt_d9]
  have r : 0 ≤ pressR z := by unfold pressR; positivity
  have g : pressR z ≤ 1/2 := by
    unfold pressR
    rw [div_le_iff₀ (by positivity)]
    linarith [(exp_le_exp.mpr zle).trans
      (exp_le_two_add_div_two_sub (by norm_num) (by norm_num))]
  have l := pressZero_bounds L (pressChild L j false) (O.legal (pressChild L j false) (p j)).1
  have u := pressZero_bounds L (pressChild L j true) (O.legal (pressChild L j true) (p j)).1
  exact (mul_le_of_le_one_right (mul_nonneg r l.1) u.2).trans
    ((mul_le_of_le_one_right r l.2).trans g)

theorem PressOpt.full (hc : canonicalRows L) (hu : pressPiece L U)
    (hμ : μ ∈ splitLaws L n) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (ht : pressFloor p U t)
    (he : ¬pressMissing L V U) : O.bound V μ U t := by
  rw [bound,ite_eq_right he,charge,refLaw,ite_eq_right he,deficit,
    pressFull_actual hc hu he hμ.1 hs hp C,←sub_add_eq_sub_sub]
  unfold P
  exact O.gap U hu t ht μ hμ


def PressOpt.y (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  pressZero L U (O.refLaw V μ U t)

def PressOpt.spare (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  O.deficit V μ U t / t - (7/5) * O.charge V μ U t

theorem PressOpt.credit (hh : PressSection L n V) (hp : ∀ i, 0 < p i)
    (hu : pressPiece L U) (ht : pressFloor p U t) (ht' : 0 < t)
    (hμ : μ ∈ splitLaws L n) (he : O.bound V μ U t) :
    pressCredit (pressMissing L V U) (O.X U t) (O.y V μ U t) (O.spare V μ U t) := by
  have x := pressZero_bounds L U (O.legal U t).1
  have y := pressZero_bounds L U (O.refLaw_ref hu ht hμ V).1
  refine ⟨x.1,x.2,y.1,y.2,?_⟩
  unfold bound at he
  unfold spare PressOpt.y charge refLaw
  by_cases hd : pressMissing L V U
  · rw [ite_eq_left hd] at he
    simp only [ite_eq_left hd,pressKL,sub_self,mul_zero,sum_const_zero,sub_zero]
    refine ⟨O.half hp hh.tree hu ht (fun hv => pressVacant_full hv hh.upper hd),
      fun s hs hu => ?_⟩
    rw [le_div_iff₀ ht']
    linarith only [he s hs hu]
  rw [ite_eq_right hd,charge,refLaw,ite_eq_right hd] at he
  rw [ite_eq_right hd,ite_eq_right hd]
  refine ⟨rfl,sub_nonneg.mpr ?_⟩
  rw [le_div_iff₀ ht']
  linarith only [he]

theorem pressChild_floor (hp : p ∈ conePrices L) (i : Slot k) (d : Bool) :
    pressFloor p (pressChild L i d) (p i) :=
  ⟨hp.1.1 _,fun j hj => hp.2 i j ((pressChild_mem L i j d).mp hj).1⟩

end
end Rigidity
