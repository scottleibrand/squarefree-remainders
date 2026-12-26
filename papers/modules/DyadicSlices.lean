import DyadicCycle

/-! A block with exactly t leading choices is a translated, rescaled interval of residues. -/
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

lemma active (e : h = w+t) (lo : 2^w ≤ i) (hi : i < 2^(w+1)) :
    starts h i = (range t).image (fun j => w+1+j) := by
  ext a
  rw [starts,mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨l,b⟩
    have z : w < a := by
      by_contra! m
      exact b.not_ge ((Nat.pow_le_pow_right (by decide) m).trans lo)
    exact ⟨a-(w+1),mem_range.mpr (by omega),by omega⟩
  rintro ⟨j,hj,rfl⟩
  have l := mem_range.mp hj
  exact ⟨by omega,hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

def root (B w i : ℕ) :=
  let c := 2^(w+1)
  c^((modulus B).totient-1)*(opposite B 1+2*i)

lemma root_eq (B w i : ℕ) :
    1 + 2^(w+1) * root B w i ≡ 2*i [MOD modulus B] := by
  have p := Nat.totient_pos.mpr (modulus_pos B)
  have u := Nat.ModEq.pow_totient ((modulus_odd B).pow_left (w+1))
  unfold root
  dsimp only
  rw [← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel p]
  have a := (u.mul_right (opposite B 1+2*i)).add_left 1
  rw [Nat.one_mul,← Nat.add_assoc] at a
  exact a.trans (by simpa using (Terminal.zero B 1).add_right (2*i))

lemma root_inj (B w u : ℕ) (hi : i < modulus B) (hj : j < modulus B)
    (same : root B w (u+i) ≡ root B w (u+j) [MOD modulus B]) : i = j := by
  have e := (root_eq B w (u+i)).symm.trans
    (((same.mul_left (2^(w+1))).add_left 1).trans (root_eq B w (u+j)))
  have z := Nat.ModEq.cancel_left_of_coprime (modulus_odd B).symm e
  exact (Nat.ModEq.add_left_cancel' u z).eq_of_lt_of_lt hi hj

lemma mark_eq (cy : cycle B T) (lt : i < 2^h) (le : w+1+j ≤ h)
    (res : root B w i ≡ x [MOD modulus B]) (r : ℕ) :
    mark B T h r i (w+1+j) = term B T r x j := by
  let s := parent h (w+1+j)
  let y := EdgeLaw.target B (input h i) s
  have d : (input h i) + (2*i+1) = 2^(h+2) := by
    rw [input,pow_succ,pow_succ];omega
  have u : value s + 2^(w+1+(1+j)) + 2 = 2^(h+2) := by
    rw [show w+1+(1+j)=w+1+j+1 by omega,show value s + _ = _ from parent_value
      (show w+1+j < h+1 by omega)]
    have a := WeightCounts.whole (h+1)
    have b := (WeightCounts.full_info (h+1)).1
    rw [pow_succ,pow_succ]
    omega
  have m : input h i + y ≡ value s [MOD modulus B] := EdgeLaw.target_residue ..
  have eq : 1+(y+2^(w+1+(1+j))) ≡ 2*i [MOD modulus B] := by
    apply Nat.ModEq.add_left_cancel' (input h i+1)
    rw [show input h i+1+(1+(y+2^(w+1+(1+j)))) =
         input h i+y+2^(w+1+(1+j))+2 by omega,
        show input h i+1+2*i = 2^(h+2) by omega]
    exact ((m.add_right _).add_right _).trans (by rw [u])
  have b : 1+2^(w+1)*x ≡ 2*i [MOD modulus B] :=
    ((res.symm.mul_left _).add_left _).trans (root_eq ..)
  have a := Nat.ModEq.add_left_cancel' 1 (eq.trans b.symm)
  have z : y ≡ 2^(w+1)*(x+opposite B (2^(1+j))) [MOD modulus B] := by
    rw [Nat.left_distrib]
    apply Nat.ModEq.add_right_cancel' (2^(w+1+(1+j)))
    refine a.trans ?_
    symm
    rw [pow_add 2 (w+1) (1+j),Nat.add_assoc,Nat.add_comm _ (_*2^(1+j)),← Nat.left_distrib]
    simpa using ((Terminal.zero B (2^(1+j))).mul_left (2^(w+1))).add_left (2^(w+1)*x)
  exact (periodic z T r).trans (rotate cy ..)

#print axioms mark_eq

end
end DyadicEdge
