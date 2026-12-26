import DyadicLift

/-! After fixing the residue modulo nine, the other prime-square tests have their usual mean. -/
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

lemma fiber_sum (ge : 3 ≤ B) (a k T u : ℕ) :
    ∑ x : ZMod (rest B), model B T k (lift B a x+u) =
      (rest B:ℝ)*(factor (primes B \ primes 3)*model 3 T k (a+u)) := by
  let S := primes B \ primes 3
  have eq (w : List ℕ) :
      ∑ x : ZMod (rest B), flag (safe B (lift B a x + u) w) =
      (rest B:ℝ)*factor S * flag (safe 3 (a+u) w) := by
    rw [← rest_volume (M:=rest B) rest_prime rfl (shift w),Representation.volume,sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (u : ZMod (rest B)))
    intro x
    have z : lift B a x + u ≡ (x+(u:ZMod (rest B))).val [MOD rest B] := by
      apply ((right B a x).add_right u).trans
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    rw [safe_split ge _ (a+u) _ ((left B a x).add_right u) z,flag_and,mul_comm]
    rfl
  simp only [model_eq,Representation.total,← sum_div]
  rw [sum_comm]
  simp_rw [eq]
  rw [← mul_sum,div_eq_mul_inv,div_eq_mul_inv]
  ring

lemma fiber (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) (a u : ℕ) :
    (∑ x : ZMod (rest B), model B T r (lift B a x+u)) / (rest B:ℝ) =
      relative r (a+u) * expected B := by
  have p := rest_pos B
  have c : cycle 3 T := ⟨cy.1, fun q pr op l => cy.2 q pr op (l.trans ge)⟩
  rw [fiber_sum ge,mul_div_cancel_left₀ _ (by positivity),independent c period_six,
      three rp,split_expected ge]
  ring

lemma finite_mean (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) :
    lowerModel B T r id = expected B := by
  change avg (product B) (model B T r) = _
  rw [avg_lift ge _ (fun _ _ l => periodic l T r)]
  have e (a : ℕ) : (∑ x : ZMod (rest B), model B T r (lift B a x)) / (rest B:ℝ) =
      relative r a * expected B := by simpa using fiber ge cy rp a 0
  simp only [e]
  norm_num [avg,sum_range_succ,relative]
  ring

lemma shifted (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) (a i : ℕ) :
    (∑ x : ZMod (rest B), term B T r (lift B a x) i) / (rest B:ℝ) =
      relative r (a+opposite 3 (2^(1+i))) * expected B := by
  unfold term
  rw [fiber ge cy rp]
  have e : a+opposite 3 (2^(1+i)) ≡ a+opposite B (2^(1+i)) [MOD modulus 3] :=
    (Nat.ModEq.add_left_cancel' _ ((Terminal.zero ..).trans
      (Nat.ModEq.of_dvd (modulus_dvd ge) (Terminal.zero ..)).symm)).add_left _
  have h : 3 ∣ modulus 3 := by rw [mod_nine];decide
  have z : (a+opposite 3 (2^(1+i)))%3 = (a+opposite B (2^(1+i)))%3 := Nat.ModEq.of_dvd h e
  rw [relative,relative,z]

#print axioms finite_mean
#print axioms shifted

end
end DyadicEdge
