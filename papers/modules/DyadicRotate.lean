import DyadicCompare
import DyadicLawStatement

/-! Doubling rotates the period. This removes the changing absolute location of the top bits. -/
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

lemma recurrence (B T r x : ℕ) :
    model B T (r+1) x = avg T (term B T r x) :=
  model_step r B T x (fun i => opposite B (2^(1+i))) (fun _ _ => Terminal.zero ..)

lemma step (B i : ℕ) : opposite B (2^(1+(i+1))) ≡ 2*opposite B (2^(1+i)) [MOD modulus B] := by
  apply Nat.ModEq.add_left_cancel' (2^(1+(i+1)))
  refine (Terminal.zero ..).trans (Nat.ModEq.symm ?_)
  rw [← Nat.add_assoc,pow_succ',← Nat.left_distrib]
  simpa using (Terminal.zero B (2^(1+i))).mul_left 2

lemma shift_end (pow : 2^T ≡ 1 [MOD modulus B]) (n r : ℕ) :
    term B T r n T = term B T r n 0 := by
  apply periodic _ _ _
  apply Nat.ModEq.add_left
  apply Nat.ModEq.add_left_cancel' (2^(1+T))
  refine (Terminal.zero ..).trans ?_
  have h : 2^(1+T) ≡ 2^(1+0) [MOD modulus B] := by rw [pow_add];simpa using pow.mul_left 2
  exact ((h.add_right _).trans (Terminal.zero ..)).symm

lemma base (B n : ℕ) : safe B (2*n) [] ↔ safe B n [] := by
  have eq (x : ℕ) (p : ℕ) : shift [] ≡ x [MOD p^2] ↔ p^2 ∣ x := by
    change 0 ≡ x [MOD p^2] ↔ _
    rw [Nat.ModEq.comm,Nat.modEq_zero_iff_dvd]
  simp_rw [safe,eq]
  refine ⟨fun a p b c d u => a p b c d (dvd_mul_of_dvd_right u _),?_⟩
  intro a p b c d u
  exact a p b c d (((DigitLocal.coprime_two ⟨b,c⟩).symm.pow_left 2).dvd_of_dvd_mul_left u)

lemma double_aux (pow : 2^T ≡ 1 [MOD modulus B]) (r n : ℕ) :
    model B T r (2*n) = model B T r n := by
  induction r generalizing n with
  | zero =>
    rw [model_eq,model_eq,Representation.total,Representation.total,tuples,sum_singleton,sum_singleton,base]
  | succ r ih =>
    have eq (i : ℕ) : term B T r (2*n) (i+1) = term B T r n i := by
      rw [term,term,← ih (n+_),Nat.left_distrib]
      exact periodic ((step B i).add_left _) _ _
    rw [recurrence,recurrence,avg,avg]
    congr 1
    have p := sum_range_succ' (term B T r (2*n)) T
    rw [sum_range_succ,shift_end pow] at p
    simp_rw [eq] at p
    exact add_right_cancel p

lemma double (cy : cycle B T) (r n : ℕ) : model B T r (2*n) = model B T r n := by
  rw [independent cy (common_cycle B),independent cy (common_cycle B)]
  exact double_aux (Nat.ModEq.pow_totient (modulus_odd B)) r n

lemma rotate (cy : cycle B T) (r n a : ℕ) : model B T r (2^a*n) = model B T r n := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',Nat.mul_assoc,double cy,ih]

#print axioms rotate

end
end DyadicEdge
