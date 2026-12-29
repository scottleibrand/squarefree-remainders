import Rigidity.SharpTiedLoss

namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {n : ℕ} {p : Prices k}
  {U : Finset (Slot k)} {μ : BitColumn k → ℝ} {i : Slot k}

def tiedFloor (p : Prices k) (U : Finset (Slot k)) (t : ℝ) :=
  0 ≤ t ∧ ∀ i ∈ U, t < p i

structure TiedOpt (L : SplitRows k) (n : ℕ) {p : Prices k} (C : PressCuts p) where
  a : Finset (Slot k) → ℝ → BitColumn k → ℝ
  legal : ∀ U t, a U t ∈ splitLaws L n
  best : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)
  ref : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
    ∀ μ ∈ splitLaws L n, pressReference L U μ (a U t)
  gap : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t → ∀ μ ∈ splitLaws L n,
    t*pressKL μ (a U t) (pressLetters L U) ≤
      C.objective L U t (a U t) - C.objective L U t μ
  atom : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t → ∀ W : RowSpace k,
    pressMask L ⊤ U ≤ W → ¬rowSpace L n ≤ W →
    blockMass (a U t) (sameCoset liftBits W) (pressBlack k) ≤ 2/3
  lower : ∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)
  zero : ∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → t < p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))

def tiedOptimizers (k : ℕ) : Prop :=
  ∀ L : SplitRows k, canonicalRows L → ∀ n : Fin k,
    ∀ p ∈ tiedCone L, (∀ i, 0 < p i) → ∀ C : PressCuts p, Nonempty (TiedOpt L n.val C)

variable {C : PressCuts p} (O : TiedOpt L n C)
  {V : RowSpace k} {t : ℝ}

def TiedOpt.X (U : Finset (Slot k)) (t : ℝ) := pressZero L U (O.a U t)
def TiedOpt.P (U : Finset (Slot k)) (t : ℝ) := C.objective L U t (O.a U t)

def TiedOpt.refLaw (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  if pressMissing L V U then μ else O.a U t

def TiedOpt.charge (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  pressKL μ (O.refLaw V μ U t) (pressLetters L U)

def TiedOpt.deficit (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  O.P U t - (∑ i ∈ U, C.actual L V μ i) - pressReward t * pressZero L U μ

def TiedOpt.bound (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  if pressMissing L V U then
    ∀ s : ℝ, 0 ≤ s → s ≤ 28/100 →
      2*t*((28/1000)*O.X U t + s*(O.X U t - pressZero L U μ)) ≤
        O.deficit V μ U t
  else t * O.charge V μ U t ≤ O.deficit V μ U t

theorem TiedOpt.refLaw_ref (hu : pressPiece L U) (ht : tiedFloor p U t)
    (hμ : μ ∈ splitLaws L n) (V : RowSpace k) :
    pressReference L U μ (O.refLaw V μ U t) := by
  unfold refLaw
  split
  · exact pressSelf L U hμ.1
  exact O.ref _ hu _ ht _ hμ

theorem TiedOpt.charge_pos (hu : pressPiece L U) (ht : tiedFloor p U t)
    (hμ : μ ∈ splitLaws L n) (V : RowSpace k) :
    0 ≤ O.charge V μ U t := by
  have h := O.refLaw_ref hu ht hμ V
  exact pressKL_nonneg hμ.1 h.1 (pressLetters_equiv L U) h.2

theorem TiedOpt.half (hp : ∀ i, 0 < p i) (hc : canonicalRows L)
    (hu : pressPiece L U) (ht : tiedFloor p U t) (he : ¬pressVacant n U) :
    O.X U t ≤ 1/2 := by
  obtain ⟨j,hj,rfl⟩ := (pressPiece_cases hc hu).resolve_left he
  have le := ht.2 j (mem_insert_self ..)
  apply le_trans (O.zero j hj t ht.1 le)
  let z := pressReward t / p j
  have zle : z < log 2 := by
    rw [show z = log 2 * t / p j by rfl,div_lt_iff₀ (hp j)]
    exact mul_lt_mul_of_pos_left le (log_pos (by norm_num))
  have r : 0 ≤ pressR z := by unfold pressR; positivity
  have g : pressR z ≤ 1/2 := by
    unfold pressR
    rw [div_le_iff₀ (by positivity)]
    have h := exp_lt_exp.mpr zle
    rw [exp_log (by norm_num)] at h
    linarith
  have l := pressZero_bounds L (pressChild L j false) (O.legal (pressChild L j false) (p j)).1
  have u := pressZero_bounds L (pressChild L j true) (O.legal (pressChild L j true) (p j)).1
  exact (mul_le_of_le_one_right (mul_nonneg r l.1) u.2).trans
    ((mul_le_of_le_one_right r l.2).trans g)

theorem TiedOpt.full (hc : canonicalRows L) (hu : pressPiece L U)
    (hμ : μ ∈ splitLaws L n) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ tiedCone L) (ht : tiedFloor p U t)
    (he : ¬pressMissing L V U) : O.bound V μ U t := by
  rw [bound,ite_eq_right he,charge,refLaw,ite_eq_right he,deficit,
    tiedFull_actual hc hu he hμ.1 hs hp C,←sub_add_eq_sub_sub]
  unfold P
  exact O.gap U hu t ht μ hμ


def TiedOpt.y (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  pressZero L U (O.refLaw V μ U t)

def TiedOpt.spare (V : RowSpace k) (μ : BitColumn k → ℝ) (U : Finset (Slot k)) (t : ℝ) :=
  O.deficit V μ U t / t - 1 * O.charge V μ U t

theorem TiedOpt.credit (hh : PressSection L n V) (hp : ∀ i, 0 < p i)
    (hu : pressPiece L U) (ht : tiedFloor p U t) (ht' : 0 < t)
    (hμ : μ ∈ splitLaws L n) (he : O.bound V μ U t) :
    tiedCredit (pressMissing L V U) (O.X U t) (O.y V μ U t) (O.spare V μ U t) := by
  have x := pressZero_bounds L U (O.legal U t).1
  have y := pressZero_bounds L U (O.refLaw_ref hu ht hμ V).1
  refine ⟨x.1,x.2,y.1,y.2,?_⟩
  unfold bound at he
  unfold spare TiedOpt.y charge refLaw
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

theorem tiedChild_floor (hp : p ∈ tiedCone L) (i : Slot k) (d : Bool) :
    tiedFloor p (pressChild L i d) (p i) :=
  ⟨hp.1 _,fun j hj => hp.2 i j ((pressChild_mem L i j d).mp hj).1⟩

end
end Rigidity
