import TripleArrival
import TripleClock
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace TripleCount
open Finset Real MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ}
def gaps (x : Times n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0
def partialTime (x : Times n) (k : ℕ) := ∑ i ∈ range k, gaps x i
def arrivals (a : ℝ) (x : Times n) : Times n := fun i => partialTime x (i.val+1) + a
def walk (d : ℕ → ℝ) (x : Times n) (k : ℕ) := ∑ i ∈ range k, (gaps x i - d i)

def stairs (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0

theorem stairs_apply (x : Times n) (i : Fin n) :
    Matrix.toLin' (stairs n) x i = partialTime x (i.val+1) := by
  rw [Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  simp only [stairs,Matrix.of_apply,ite_mul,one_mul,zero_mul,←sum_filter]
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  · intro a _ b _ e
    exact Fin.ext e
  · intro j hj
    have a := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨⟨j,lt_of_le_of_lt a i.isLt⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
  · intro j _
    simp [gaps]

theorem gapVolume (a : ℝ) (E : Set (Times n)) :
    MeasureTheory.volume (arrivals a ⁻¹' E) = MeasureTheory.volume E := by
  have tri : (stairs n).IsLowerTriangular := by
    intro i j h
    have q : i < j := h
    simp [stairs,not_le.mpr q]
  have det : LinearMap.det (Matrix.toLin' (stairs n)) = 1 := by
    rw [LinearMap.det_toLin',Matrix.det_of_isLowerTriangular _ tri]
    simp [stairs]
  let b : Times n := fun _ => a
  have eq : arrivals (n:=n) a = (fun y : Times n => y + b) ∘ Matrix.toLin' (stairs n) := by
    funext x i
    simp only [Function.comp_apply,Pi.add_apply,stairs_apply,arrivals,b]
  rw [eq,Set.preimage_comp,Measure.addHaar_preimage_linearMap _
    (show LinearMap.det (Matrix.toLin' (stairs n)) ≠ 0 by rw [det];norm_num),det,
    measure_preimage_add_right]
  simp

theorem trackFinite (N : ℕ) (w : ℝ) (n : ℕ) :
    MeasureTheory.volume {t : Times n | Track N w t} < ∞ := by
  have sub : {t : Times n | Track N w t} ⊆ Set.Icc (0:Times n) (fun _ => log N) := by
    intro t ht
    change Track N w t at ht
    refine ⟨ht.pos,?_⟩
    intro i
    change t i ≤ log N
    have a := (single_le_sum (f:=fun j => exp (t j)) (fun _ _ => (exp_pos _).le)
      (mem_univ i)).trans ht.small
    linarith [add_one_le_exp (t i),exp_pos (t i)]
  exact (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top

theorem transferGaps {N : ℕ} {w : ℝ} {E : Set (Times n)} {a : ℝ}
    (track : ∀ x ∈ E, Track N w (arrivals a x)) :
    MeasureTheory.volume E < ∞ ∧ MeasureTheory.volume.real E ≤ pathVolume N w n := by
  have q : MeasureTheory.volume E ≤ MeasureTheory.volume {t : Times n | Track N w t} :=
    (measure_mono (show E ⊆ arrivals a ⁻¹' {t : Times n | Track N w t} from track)).trans_eq
      (gapVolume a _)
  exact ⟨q.trans_lt (trackFinite N w n), ENNReal.toReal_mono (trackFinite N w n).ne q⟩
end
end TripleCount
#print axioms TripleCount.gapVolume
#print axioms TripleCount.transferGaps
