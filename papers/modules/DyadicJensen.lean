import DyadicLimit

/-! Averaging translated copies preserves the mean and contracts convex statistics. -/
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

lemma translate (B T r j : ℕ) (f : ℝ → ℝ) :
    avg (product B) (fun x => f (term B T r x j)) = lowerModel B T r f := by
  rw [lowerModel,Terminal.product_eq,avg,avg]
  congr 1
  refine permute (u:=fun i => i+opposite B (2^(1+j))) (modulus_pos _) ?_ ?_
  · intro i hi k hk eq
    exact (Nat.ModEq.add_right_cancel' _ eq).eq_of_lt_of_lt hi hk
  intro i _
  exact congrArg f (periodic (Nat.mod_modEq _ _).symm T r)

lemma one (B T r : ℕ) (f : ℝ → ℝ) : atLength B T r 1 f = lowerModel B T r f := by
  rw [← translate B T r 0 f,atLength]
  simp only [avg,sum_range_one,Nat.cast_one,div_one]

lemma mix_avg (B T r : ℕ) (f : ℝ → ℝ) (p : 0 < t) :
    avg (product B) (fun x => avg t (fun j => f (term B T r x j))) = lowerModel B T r f := by
  have eq (j : ℕ) :
      (∑ x ∈ range (product B), f (term B T r x j)) / (product B:ℝ) = lowerModel B T r f :=
    translate ..
  unfold avg
  rw [← sum_div,sum_comm,div_right_comm,Finset.sum_div]
  simp_rw [eq]
  rw [sum_scale,size,card_range,mul_div_cancel_left₀ _ (by positivity)]

lemma same (B T r : ℕ) (p : 0 < t) :
    atLength B T r t id = lowerModel B T r id :=
  mix_avg B T r id p

lemma convex_avg (cf : ConvexOn ℝ (Set.Icc 0 1) f) (p : 0 < t) (X : ℕ → ℝ)
    (b : ∀ j, 0 ≤ X j ∧ X j ≤ 1) :
    f (avg t X) ≤ avg t (fun j => f (X j)) := by
  have eq : ∑ _j ∈ range t, (1:ℝ)/t = 1 := by
    rw [sum_scale,size,card_range,mul_one_div,div_self (by positivity)]
  have h := cf.map_sum_le (p:=X) (fun _ _ => by positivity) eq (fun i _ => b i)
  simp only [smul_eq_mul,one_div,inv_mul_eq_div,← Finset.sum_div] at h
  exact h

lemma jensen (cy : cycle B T) (cf : ConvexOn ℝ (Set.Icc 0 1) f) (r : ℕ) (p : 0 < t) :
    atLength B T r t f ≤ lowerModel B T r f := by
  rw [← mix_avg B T r f p,atLength,avg,avg]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    convex_avg cf p _ (fun _ => model_range cy.1 ..)) (by positivity)

#print axioms jensen

end
end DyadicEdge
