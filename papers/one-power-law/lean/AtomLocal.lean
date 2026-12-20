import AtomVariance

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A one-coordinate concentration bound. The d active labels
partition the survivors before this prime was tested. -/

def band (z ε v : ℝ) := flag (|v-z| ≤ ε)
def above (z ε v : ℝ) := flag (z-ε ≤ v)

lemma band_abs (z ε v : ℝ) : |band z ε v| ≤ 1 :=
  (abs_of_nonneg (nn _)).le.trans (flag_le_one _)

lemma above_abs (z ε v : ℝ) : |above z ε v| ≤ 1 :=
  (abs_of_nonneg (nn _)).le.trans (flag_le_one _)

lemma above_mono (z ε : ℝ) (le : v ≤ C) : above z ε v ≤ above z ε C := by
  by_cases h : z-ε ≤ v
  · rw [above,above,yes h,yes (h.trans le)]
  rw [above,no h]
  exact nn _

structure Cells (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (v : ℝ) : Prop where
  inside : S ⊆ range N
  many : 1 ≤ size S
  zero : ∀ i ∈ range N, i ∉ S → f i = v
  down : ∀ i ∈ S, f i ≤ v
  cap : ∀ i ∈ S, (v-f i)*size S ≤ 1
  total : ∑ i ∈ S, (v-f i) = v

lemma drop_count (c : Cells N S f v) (small : 6*ε*size S ≤ z) (ep : 0 < ε) :
    z/2 * size S * band z ε v ≤
      ∑ i ∈ S, (above z ε v - above z ε (f i)) := by
  by_cases b : |v-z| ≤ ε
  · rw [band,yes b,mul_one]
    have hi := (abs_le.mp b).2
    have lo := (abs_le.mp b).1
    have av : above z ε v = 1 := yes (by linarith)
    have bound (i) (h : i ∈ S) :
        (v-f i)*size S ≤ 2*ε*size S + (above z ε v - above z ε (f i)) := by
      rw [av,above]
      by_cases ok : z-ε ≤ f i
      · rw [yes ok,sub_self,add_zero]
        exact mul_le_mul_of_nonneg_right (by linarith) (size_nonneg _)
      rw [no ok,sub_zero]
      exact (c.cap i h).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (size_nonneg _)))
    have h := sum_le_sum bound
    rw [← sum_mul,c.total,sum_add_distrib,sum_scale] at h
    have step : z/2+2*ε*size S ≤ v := by nlinarith [c.many]
    linarith only [h, mul_le_mul_of_nonneg_right step (size_nonneg S)]
  rw [band,no b,mul_zero]
  exact sum_nonneg (fun i hi => sub_nonneg.mpr (above_mono z ε (c.down i hi)))

lemma drop_full (c : Cells N S f v) (small : 6*ε*size S ≤ z) (ep : 0 < ε) :
    z/2 * size S * band z ε v ≤
      ∑ i ∈ range N, (above z ε v - above z ε (f i)) := by
  refine (drop_count c small ep).trans_eq ?_
  exact sum_subset c.inside fun i hi h => by rw [c.zero i hi h,sub_self]

end
end LocalLaw
