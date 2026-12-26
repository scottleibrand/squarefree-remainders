import DyadicSlices

/-! The last incomplete period costs at most one modulus in each block. -/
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

variable {w u : ℕ}

lemma guess_eq (cy : cycle B T) (e : h = w+t) (lo : 2^w ≤ i)
    (hi : i < 2^(w+1)) (tp : 0 < t) (r : ℕ) :
    guess B T h r i = avg t (term B T r (root B w i % modulus B)) := by
  have lt : i < 2^h := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have one : Function.Injective (fun j : ℕ => w+1+j) := by
    intro a b e
    exact Nat.add_left_cancel e
  rw [guess,width,size,active e lo hi,sum_image one.injOn,
    card_image_of_injective _ one,card_range,avg]
  congr 1
  refine sum_congr rfl fun j hj => mark_eq cy lt (by have := mem_range.mp hj;omega)
    (Nat.mod_modEq _ _).symm r

lemma lower_cost (cy : cycle B T) (ok : good f L) (h r : ℕ) :
    |(∑ i ∈ range (2^h), f (model B T r (input h i))) -
      (2:ℝ)^h * lowerModel B T r f| ≤ modulus B := by
  have unit := lower_unit cy ok r
  rw [← show ((2^h:ℕ):ℝ) = 2^h by push_cast; rfl]
  refine partial_sum (modulus_pos _) unit.1 unit.2 (fun i _ => ok.2.1 _
    (model_range cy.1 B r (input h i)).1 (model_range cy.1 B r (input h i)).2) ?_
  intro u fit
  rw [lowerModel,Terminal.product_eq,avg,mul_div_cancel₀ _
    (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (modulus_pos _).ne')]
  refine permute (u:=fun j => input h (u+j)) (modulus_pos _) ?_ ?_
  · intro i hi j hj eq
    have back (a : ℕ) (ha : a < modulus B) :
        input h (u+a) + 2*a = input h u := by
      rw [input,input,pow_succ,pow_succ];omega
    have a : 2*i ≡ 2*j [MOD modulus B] :=
      Nat.ModEq.add_left_cancel eq (by rw [back i hi,back j hj])
    exact (Nat.ModEq.cancel_left_of_coprime (modulus_odd B).symm a).eq_of_lt_of_lt hi hj
  intro i _
  exact congrArg f (periodic (Nat.mod_modEq _ _).symm T r)

lemma upper_cost (cy : cycle B T) (ok : good f L) (eq : h = w+t)
    (tp : 0 < t) (r : ℕ) :
    |(∑ i ∈ range (2^w), f (guess B T h r (2^w+i))) -
      (2:ℝ)^w * atLength B T r t f| ≤ modulus B := by
  have unit := length_unit cy ok tp r
  rw [← show ((2^w:ℕ):ℝ) = 2^w by push_cast; rfl]
  refine partial_sum (modulus_pos _) unit.1 unit.2 ?_ ?_
  · intro i l
    have lt : 2^w+i < 2^h := by
      have z := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show w+1 ≤ h by omega)
      rw [pow_succ] at z
      omega
    exact ok.2.1 _ (guess_range cy.1 lt B r).1 (guess_range cy.1 lt B r).2
  intro u fit
  rw [atLength,Terminal.product_eq,avg,mul_div_cancel₀ _
    (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (modulus_pos _).ne')]
  simp only [← Nat.add_assoc]
  refine permute (u:=fun i => root B w (2^w+u+i)) (modulus_pos _)
    (fun i hi j hj => root_inj B w _ hi hj) ?_
  intro i hi
  exact congrArg f (guess_eq cy eq (by omega) (by rw [pow_succ];omega) tp r)

#print axioms lower_cost
#print axioms upper_cost

end
end DyadicEdge
