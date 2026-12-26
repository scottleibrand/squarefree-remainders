import PrefixFailures

/-! Transfer a full-block L1 approximation before cutting it into cells. This reuses exactly the same large-prime bound for each statistic. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open DyadicEdge (tail guess guess_range box_add const_box uniform_weights slack)
open DyadicLaw (good)
variable {P E : ℕ → ℝ}

lemma fraction_range (n k : ℕ) (odd : Odd n) : 0 ≤ fraction k n ∧ fraction k n ≤ 1 := by
  refine ⟨by unfold fraction;positivity,?_⟩
  by_cases e : D k n = 0
  · simp [fraction,e]
  exact (div_le_one (show 0 < (D k n:ℝ) by positivity)).mpr
    (Nat.cast_le.mpr (Buffer.smaller odd k))

lemma residue (ok : DyadicLaw.good f R) (bp : 0 < B) (le : k ≤ h)
    (bound : ∀ i < 2^h, 0 ≤ P i ∧ P i ≤ 1)
    (dist : ∀ i < 2^h, |truncated B k (input h i)-P i| ≤ δ + E i) :
    box h (fun i => |f (fraction k (input h i))-f (P i)|) ≤
      R * (5/(B:ℝ) + δ + box h E) := by
  let loss i := |fraction k (input h i)-truncated B k (input h i)|
  have s : box h loss ≤ 5/(B:ℝ) := (tail h k B le bp).2
  refine le_trans (b:=R * box h (fun i => loss i + δ + E i)) ?_ ?_
  · rw [box,box,← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    have l := mem_range.mp hi
    have c := fraction_range _ k (DyadicEdge.bounds l).2.2
    refine (ok.2.2 _ _ c.1 c.2 (bound i l).1 (bound i l).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ ok.1.le
    exact (abs_sub_le _ (truncated B k (input h i)) _).trans
      ((add_le_add le_rfl (dist i l)).trans_eq (add_assoc ..).symm)
  rw [box_add,box_add,const_box]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add s le_rfl) le_rfl) ok.1.le

def earlyP (B T r : ℕ) (f : ℝ → ℝ) (h i : ℕ) := f (model B T r (input h i))
def lateP (B T r : ℕ) (f : ℝ → ℝ) (h i : ℕ) := f (guess B T h r i)

lemma estimate (ok : DyadicLaw.good f R) (rp : 0 < r) (bp : 0 < B) (cy : cycle B T) (ep : 0 < ε) :
    ∀ᶠ h in atTop, discrepancy (takePowers r f) (earlyP B T r f) h ≤ 5*R/B+ε ∧
      discrepancy (leave r f) (lateP B T r f) h ≤ 5*R/B+ε := by
  have lp := ok.1
  let δ := ε/(2*R)
  have dp : 0 < δ := by unfold δ;positivity
  have e : R*δ = ε/2 := by unfold δ;field_simp
  obtain ⟨N,p⟩ := EdgeLaw.local_ends cy rp dp
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop r,
    (DyadicEdge.small r).eventually (gt_mem_nhds dp)] with h big rh a
  have z (i : ℕ) (l : i < 2^h) := p (input h i) (DyadicEdge.bounds l).2.2
    (by rw [DyadicEdge.ht l];omega)
  constructor
  · have v := residue (P:=fun i => model B T r (input h i)) (E:=fun _ => 0)
      (δ:=δ) ok bp rh (fun _ _ => model_range cy.1 ..)
      (fun i l => (z i l).1.trans_eq (add_zero δ).symm)
    rw [const_box,add_zero,mul_add,← mul_div_assoc,mul_comm R (5:ℝ),e] at v
    exact v.trans (add_le_add le_rfl (half_le_self ep.le))
  let k := h-r
  have eq : h = k+r := (Nat.sub_add_cancel rh).symm
  let E i := |EdgeLaw.predict B T (h+1) k r (input h i) - guess B T h r i|
  have b : box h E ≤ slack h r := uniform_weights eq rp cy.1 B
  have dist (i : ℕ) (l : i < 2^h) :
      |truncated B k (input h i)-guess B T h r i| ≤ δ + E i := by
    have d0 := (z i l).2 k (by rw [DyadicEdge.ht l,eq])
    rw [DyadicEdge.ht l] at d0
    exact (abs_sub_le _ _ _).trans (add_le_add d0 le_rfl)
  have v := residue ok bp (show k ≤ h by omega) (fun i l => guess_range cy.1 l B r) dist
  have em : discrepancy (leave r f) (lateP B T r f) h =
      box h (fun i => |f (fraction k (input h i))-f (guess B T h r i)|) := by
    rw [discrepancy,box,box]
    refine congrArg (fun t : ℝ => t/(2:ℝ)^h) (sum_congr rfl fun i hi => ?_)
    rw [leave,omission (mem_range.mp hi)]
    rfl
  rw [em]
  have y := mul_le_mul_of_nonneg_left (b.trans a.le) lp.le
  rw [mul_add,mul_add,← mul_div_assoc,mul_comm R (5:ℝ)] at v
  exact v.trans (by linarith only [e,y])

#print axioms estimate

end
end Stopping
