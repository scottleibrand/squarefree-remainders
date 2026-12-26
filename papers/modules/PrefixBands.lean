import PrefixEstimate

/-! A fixed cell away from the all-ones endpoint lies wholly in one band of the geometric mixture. -/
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

open DyadicLaw (lowerModel atLength term avg)
open DyadicEdge (root guess)

lemma band (bp : 0 < b) (lt : b < 2^d) :
    ∃ q t, 2^q ≤ b ∧ b < 2^(q+1) ∧ d=q+t ∧ 0<t := by
  let q := Nat.log 2 b
  have low : 2^q ≤ b := Nat.pow_log_le_self 2 bp.ne'
  have hi : q < d := lt_of_not_ge (fun u => (low.trans_lt lt).not_ge
    (Nat.pow_le_pow_right (by decide) u))
  exact ⟨q,d-q,low,Nat.lt_pow_succ_log_self (by decide) b,by omega,by omega⟩

lemma upper_band {q : ℕ} (cy : cycle B T) (ok : DyadicLaw.good f R)
    (lo : 2^q ≤ b) (hi : b < 2^(q+1)) (e : d=q+t) (p : 0<t) (w : ℕ) (r : ℕ) :
    |view (lateP B T r f) d b w - atLength B T r t f| ≤ (modulus B:ℝ)/2^w := by
  have mp := modulus_pos B
  have lt : b < 2^d := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have a := DyadicEdge.length_unit cy ok p r
  have bounds (i : ℕ) (l : i < 2^w) :=
    DyadicEdge.guess_range cy.1 (NoHit.slice_fit lt l rfl) B r
  refine permutes mp (fun i l => ok.2.1 _ (bounds i l).1 (bounds i l).2) a ?_
  intro u fit
  rw [atLength,Terminal.product_eq,avg,mul_div_cancel₀ _
    (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr mp.ne')]
  unfold lateP
  simp only [← Nat.add_assoc]
  refine DyadicEdge.permute (u:=fun j => root B (w+q) (b*2^w+u+j)) mp
    (fun _ li _ lj => DyadicEdge.root_inj B (w+q) _ li lj) ?_
  intro i li
  have l : 2^(w+q) ≤ b*2^w+u+i := by
    rw [add_comm w,pow_add]
    have := Nat.mul_le_mul_right (2^w) lo
    omega
  have h : b*2^w+u+i < 2^(w+q+1) := by
    rw [show w+q+1=q+1+w by omega,pow_add _ (q+1) w]
    have x := Nat.mul_le_mul_right (2^w) hi
    rw [Nat.succ_mul] at x
    omega
  exact congrArg f (DyadicEdge.guess_eq cy (show w+d=w+q+t by omega) l h p r)

lemma lower_band (cy : cycle B T) (ok : DyadicLaw.good f R)
    (lt : b < 2^d) (w r : ℕ) :
    |view (earlyP B T r f) d b w - lowerModel B T r f| ≤ (modulus B:ℝ)/2^w := by
  rw [lowerModel,Terminal.product_eq]
  exact falling (fun x => f (model B T r x)) B
    (fun x => ok.2.1 _ (model_range cy.1 B r x).1 (model_range cy.1 B r x).2)
    (fun x => congrArg f (periodic (Nat.mod_modEq x _).symm T r)) lt w

#print axioms upper_band
#print axioms lower_band

end
end Stopping
