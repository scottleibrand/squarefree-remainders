import Rigidity.PressLayers
import Rigidity.PressureAnalysis

/-! Aggregate all intervals with the same active prefix, with any
initial unused time placed at the empty tree. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

def pressAt (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1)) : Fin k :=
  ⟨(univ.filter fun i => P.start i ≤ q).card,by
    have h := card_le_univ (univ.filter fun i => P.start i ≤ q)
    rw [Fintype.card_fin] at h
    omega⟩

variable (P : PressLayout F) (hk : 2 ≤ k)

theorem pressAt_iff (q : Fin (r+1)) (i : Slot k) :
    i.val < (pressAt P hk q).val ↔ P.start i ≤ q := by
  let S := univ.filter fun i => P.start i ≤ q
  change i.val < S.card ↔ _
  rw [←Fin.card_Iio i]
  constructor
  · intro h
    by_contra h'
    apply h.not_ge
    exact card_le_card fun j hj => mem_Iio.mpr (lt_of_not_ge fun e =>
      h' ((P.ordered e).trans (mem_filter.mp hj).2))
  intro h
  apply card_lt_card
  exact ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,(P.ordered (mem_Iio.mp hj).le).trans h⟩,
    fun hs => lt_irrefl _ (mem_Iio.mp (hs (mem_filter.mpr ⟨mem_univ _,h⟩)))⟩

def pressDur (P : PressLayout F) (hk : 2 ≤ k) (b : ℝ) (i : Fin k) :=
  (if i.val = 0 then 1-F.time 0 else 0) +
    ∑ q, if pressAt P hk q = i then stageLength F b q else 0

theorem pressDur_apply (b : ℝ) (f : Fin k → ℝ) :
    (∑ i, pressDur P hk b i * f i) = (1-F.time 0) * f ⟨0,by omega⟩ +
      ∑ q, stageLength F b q * f (pressAt P hk q) := by
  simp only [pressDur,add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (f := fun i q =>
    if pressAt P hk q = i then stageLength F b q * f i else 0)]
  congr 1
  · rw [sum_eq_single_of_mem (⟨0,by omega⟩ : Fin k) (mem_univ _)]; simp
    exact fun i _ h => ite_eq_right (fun e => h (Fin.ext e))
  simp

theorem pressDur_splitTime (b : ℝ) (i : Slot k) :
    splitTime (pressDur P hk b) b i = F.time (P.start i) := by
  have h := pressDur_apply P hk b (fun j => if i.val < j.val then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,not_lt_zero,↓reduceIte,zero_add,pressAt_iff,
    pressStage_sum] at h
  rw [splitTime,h]
  ring

theorem pressDur_total (b : ℝ) :
    ∑ i, pressDur P hk b i = 1 - b := by
  have h := pressDur_apply P hk b (fun _ => 1)
  have t := pressStage_sum F b 0
  simp only [Fin.zero_le,↓reduceIte] at t
  simp only [mul_one,t] at h
  linarith

theorem pressDur_nonneg (ht : b < F.time (Fin.last r)) (i : Fin k) :
    0 ≤ pressDur P hk b i := by
  unfold pressDur
  apply add_nonneg
  · split
    · exact sub_nonneg.mpr (F.timeRange 0).2
    exact le_rfl
  refine sum_nonneg fun j _ => ?_
  split
  · exact pressStage_nonneg ht j
  exact le_rfl

theorem pressEmpty (L : SplitRows k) (p : Prices k) : splitPressure L 0 p = 0 := by
  obtain ⟨g,hg,e⟩ := splitPressure_max L 0 p
  obtain ⟨σ,q,_,rfl⟩ := Set.mem_iUnion.mp hg
  simpa [splitGradient] using e

/-- Pointwise inequality required only at one fixed stage, with
no terminal charge and no assumption of entropy feasibility. -/
def pressPoint (k : ℕ) (hk : 2 ≤ k) : Prop :=
  ∀ {r : ℕ} {F : EntropyFlag k r} (P : PressLayout F) (q : Fin (r+1)),
    ∀ p ∈ conePrices P.L, ∀ C : PressCuts p,
      C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p

theorem pressUpper_layout {a : ℝ} (hc : chargedEntropy F b) (ha : separatesBy F a)
    (h : ∀ q, ∀ p ∈ conePrices P.L, ∀ C : PressCuts p,
      C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p) :
    splitProgram P.L (pressDur P hk b) b ∧ ∀ v, a ≤ splitTime (pressDur P hk b) b v := by
  obtain ⟨q,hq,hs⟩ := ha
  refine ⟨⟨hc.1,hc.2.1.trans_le (F.timeRange _).2,
    pressDur_nonneg P hk hc.2.1,pressDur_total P hk b,?_⟩,fun i => ?_⟩
  · intro p hp
    obtain ⟨C⟩ := pressCuts_exists hp.1.1
    simp_rw [pressDur_splitTime]
    rw [pressDur_apply P hk b (fun j => splitPressure P.L j.val p)]
    simp only [pressEmpty,mul_zero,zero_add]
    exact le_trans (pressBill_integrated P hc C) (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i p hp C) (pressStage_nonneg hc.2.1 i))
  rw [pressDur_splitTime]
  exact hq.trans (F.descending.antitone (P.early _ _ hs))

theorem pressureUpper_of_point (h : pressPoint k hk) : pressureUpper k := by
  intro r F b a hc ha
  obtain ⟨P⟩ := pressLayout_exists hk hc.2.2.1
  exact ⟨P.L,pressDur P hk b,P.inside,pressUpper_layout P hk hc ha (h P)⟩

end
end Rigidity
