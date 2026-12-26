import DyadicTransfer

/-! The actual fractions converge to the two finite calculations up to the stated tolerances. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

lemma small (r : ℕ) : Tendsto (fun h => slack h r) atTop (𝓝 0) := by
  have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  have b := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop 1
  have c := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (4*r)
  simpa only [slack,add_div,pow_one,zero_add] using (a.add b).add c

lemma approximation (ok : good f L) (rp : 0 < r) (bp : 0 < B) (cy : cycle B T)
    (m : ℕ) (ep : 0 < η) :
    ∀ᶠ h : ℕ in atTop,
      |early r h f - lowerModel B T r f| ≤ 5*L/B + η ∧
      |late r h f - upperModel B T r m f| ≤ 5*L/B + 1/(2:ℝ)^m + η := by
  have lp := ok.1
  let d := η / (4*L)
  have dp : 0 < d := by unfold d;positivity
  have e : L*d = η/4 := by unfold d;field_simp
  obtain ⟨N,p⟩ := EdgeLaw.local_ends cy rp dp
  have z := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have e1 := (z.const_div_atTop (modulus B:ℝ)).eventually (gt_mem_nhds (half_pos ep))
  have e2 := (z.const_div_atTop ((m:ℝ)*modulus B)).eventually (gt_mem_nhds (half_pos ep))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop r,eventually_ge_atTop m,
    (small r).eventually (gt_mem_nhds dp),e1,e2] with h big rh mh a u v
  have z (i : ℕ) (l : i < 2^h) := p (input h i) (bounds l).2.2 (by rw [ht l];omega)
  change slack h r < d at a
  constructor
  · let P i := model B T r (input h i)
    have t := transfer (P:=P) (E:=fun _ => 0) (δ:=d) ok bp rh (fun i _ => model_range cy.1 ..)
      (fun i l => (z i l).1.trans_eq (add_zero d).symm)
    rw [const_box] at t
    change |block h (fun n => f (fraction r n)) - _| ≤ _
    refine (abs_sub_le _ (box h (fun i => f (P i))) _).trans
      ((add_le_add t (lower_box cy ok h r)).trans ?_)
    rw [mul_add,mul_add,← mul_div_assoc,mul_comm L (5:ℝ)]
    linarith only [e,u,ep]
  let k := h-r
  have eq : h = k+r := (Nat.sub_add_cancel rh).symm
  let E i := |EdgeLaw.predict B T (h+1) k r (input h i) - guess B T h r i|
  have b : box h E ≤ slack h r := uniform_weights eq rp cy.1 B
  have dist (i : ℕ) (l : i < 2^h) :
      |truncated B k (input h i)-guess B T h r i| ≤ d + E i := by
    have d0 := (z i l).2 k (by rw [ht l,eq])
    rw [ht l] at d0
    exact (abs_sub_le _ _ _).trans (add_le_add d0 le_rfl)
  have t := transfer ok bp (show k ≤ h by omega) (fun i l => guess_range cy.1 l B r) dist
  change |block h (fun n => f (fraction k n)) - _| ≤ _
  refine (abs_sub_le _ (box h (fun i => f (guess B T h r i))) _).trans
    ((add_le_add t (upper_box cy ok mh r)).trans ?_)
  have y := mul_le_mul_of_nonneg_left (b.trans a.le) lp.le
  rw [mul_add,mul_add,← mul_div_assoc,mul_comm L (5:ℝ)]
  linarith only [e,v,y]

#print axioms approximation

end
end DyadicEdge
