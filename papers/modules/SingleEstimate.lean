import SingleExact

/-! Extend the common block error bound to every r including zero. With one omission the only group error is its weight. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

lemma all_estimates (ok : DyadicLaw.good f R) (r : ℕ)
    (bp : 0 < B) (cy : cycle B T) (ep : 0 < ε) :
    ∀ᶠ h in atTop, discrepancy (takePowers r f) (earlyP B T r f) h ≤ 5*R/B+ε ∧
      discrepancy (leave r f) (lateP B T r f) h ≤ 5*R/B+ε := by
  rcases Nat.eq_zero_or_pos r with rfl|rp
  · have pos := ok.1
    have small := (DyadicEdge.small 0).eventually (gt_mem_nhds (div_pos ep pos))
    filter_upwards [small] with h l
    constructor
    · have z := residue (P:=fun i => model B T 0 (input h i)) (E:=fun _ => 0)
        (δ:=0) ok bp (Nat.zero_le h) (fun _ _ => model_range cy.1 ..)
        (fun i t => by rw [initial (bounds t).2.2 B T,sub_self,abs_zero,add_zero])
      rw [const_box,add_zero,add_zero,← mul_div_assoc,mul_comm R (5:ℝ)] at z
      exact z.trans (le_add_of_nonneg_right ep.le)
    let E i := |EdgeLaw.predict B T (h+1) h 0 (input h i) - guess B T h 0 i|
    have dist (i : ℕ) (t : i < 2^h) :
        |truncated B h (input h i)-guess B T h 0 i| ≤ 0 + E i := by
      rw [last (bounds t).2.2 B T (by rw [ht t];omega),ht t,zero_add]
    have v := residue ok bp le_rfl (fun i t => guess_range cy.1 t B 0) dist
    have e : discrepancy (leave 0 f) (lateP B T 0 f) h =
        box h (fun i => |f (fraction h (input h i))-f (guess B T h 0 i)|) := by
      rw [discrepancy,box,box]
      refine congrArg (fun t : ℝ => t/(2:ℝ)^h) (sum_congr rfl fun i hi => ?_)
      rw [leave,omission (mem_range.mp hi),Nat.sub_zero]
      rfl
    rw [e]
    have y : R * box h E ≤ ε := by
      rw [mul_comm,← le_div_iff₀ pos]
      exact (weights cy.1 B h).trans l.le
    rw [add_zero,mul_add,← mul_div_assoc,mul_comm R (5:ℝ)] at v
    exact v.trans (add_le_add le_rfl y)
  exact Stopping.estimate ok rp bp cy ep

lemma distance (g : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (h : ℕ) :
    |block h g - box h (P h)| ≤ discrepancy g P h := by
  rw [block,box,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^h),
    ← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

#print axioms all_estimates

end
end SingleOmission
