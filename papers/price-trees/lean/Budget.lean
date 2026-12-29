import Compare
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Each policy has a unit integrated cost. All windows and all policies
are compared on one common time axis. -/

namespace Ties
open Finset MeasureTheory
noncomputable section

def pulse (a b x : ℝ) : ℝ → ℝ := (Set.Icc a b).indicator (fun _ => x)

lemma pulse_hasIntegral (a b x : ℝ) : Integrable (pulse a b x) :=
  (integrableOn_const (s := Set.Icc a b) (C := x)
    (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma pulse_area {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    ∫ t, pulse a b x t = (b-a)*x := by
  rw [pulse,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]

lemma mul_sample {g : ℝ → ℝ} (hg : Integrable g) (total : ∫ t, g t = 1)
    {k : ℝ} (hk : 1 ≤ k) :
    Integrable (fun t => g (k*t)) ∧ (∫ t, g (k*t)) ≤ 1 := by
  have pos : 0 < k := by linarith
  refine ⟨(integrable_comp_mul_left_iff _ pos.ne').2 hg,?_⟩
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr pos),smul_eq_mul,total,mul_one]
  exact inv_le_one_of_one_le₀ hk

variable {X B : Type} [DecidableEq X] [Fintype B] {m K : ℕ}

def clock (k : Fin K) : ℝ := (k.val : ℝ)+1

def samples (S : Choice m → ℝ → Finset X) (t : ℝ) (i : Sample m K) :=
  S i.1 (clock i.2 * t)

namespace Ledger
variable (Q : Ledger X B)

theorem budget (S : Choice m → ℝ → Finset X)
    (hf : ∀ a, Integrable (fun t => Q.cost (S a t)))
    (hc : ∀ a, ∫ t, Q.cost (S a t) = 1)
    (x b : B → ℝ) (h : ∀ v, 0 ≤ b v)
    (point : ∀ t, ∑ v, pulse (b v) (2*b v) (x v) t ≤
      ∑ p : PairIndex m K, (Q.cost (samples S t p.1) + Q.cost (samples S t p.2))) :
    ∑ v, b v * x v ≤ (Fintype.card (PairIndex m K) : ℝ) * 2 := by
  let lhs := fun v => pulse (b v) (2*b v) (x v)
  let f := fun (i : Sample m K) t => Q.cost (samples S t i)
  let rhs := fun (p : PairIndex m K) t => f p.1 t + f p.2 t
  have hL (v : B) (_ : v ∈ (univ : Finset B)) : Integrable (lhs v) :=
    pulse_hasIntegral _ _ _
  have comp (i : Sample m K) : Integrable (f i) ∧ (∫ t, f i t) ≤ 1 :=
    mul_sample (hf i.1) (hc i.1) (k := clock i.2) (by unfold clock; simp)
  have hR (p : PairIndex m K) (_ : p ∈ (univ : Finset (PairIndex m K))) :
      Integrable (rhs p) := (comp p.1).1.add (comp p.2).1
  have e := integral_mono (integrable_finsetSum univ hL) (integrable_finsetSum univ hR)
    (show (fun t => ∑ v, lhs v t) ≤ (fun t => ∑ p, rhs p t) from point)
  rw [integral_finsetSum _ hL,integral_finsetSum _ hR] at e
  calc
    _ = ∑ v, ∫ t, lhs v t := by
      apply sum_congr rfl
      intro v _
      dsimp only [lhs]
      rw [pulse_area (by linarith [h v])]
      ring
    _ ≤ _ := e
    _ ≤ ∑ _p : PairIndex m K, (2 : ℝ) := by
      apply sum_le_sum
      intro p _
      dsimp only [rhs]
      rw [integral_add (comp p.1).1 (comp p.2).1]
      linarith [(comp p.1).2,(comp p.2).2]
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end Ledger
#print axioms Ledger.budget
end
end Ties
