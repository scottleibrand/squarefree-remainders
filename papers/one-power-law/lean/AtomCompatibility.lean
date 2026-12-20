import AtomGraphQuestion
import AtomLaw

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {d u : ℕ → ℕ}

/-! The generalized CRT for any finite system of congruences with
positive moduli. Pairwise compatibility suffices. -/

lemma gcd_lcm_left (pp : 0 < p) (qp : 0 < q) (kp : 0 < k) :
    Nat.gcd p (Nat.lcm q k) = Nat.lcm (Nat.gcd p q) (Nat.gcd p k) := by
  have a : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left _ pp
  have b : 0 < Nat.gcd p k := Nat.gcd_pos_of_pos_left _ pp
  have c : 0 < Nat.lcm q k := Nat.lcm_pos qp kp
  have d : 0 < Nat.gcd p (Nat.lcm q k) := Nat.gcd_pos_of_pos_left _ pp
  apply Nat.factorization_inj d.ne' (Nat.lcm_pos a b).ne'
  rw [Nat.factorization_gcd pp.ne' c.ne',Nat.factorization_lcm qp.ne' kp.ne',
    Nat.factorization_lcm a.ne' b.ne',Nat.factorization_gcd pp.ne' qp.ne',
    Nat.factorization_gcd pp.ne' kp.ne']
  ext i
  simp only [Finsupp.inf_apply,Finsupp.sup_apply,inf_sup_left]

lemma common_modulus (h : ∀ i ∈ S, a ≡ b [MOD d i]) : a ≡ b [MOD S.lcm d] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert p S _ ih =>
    rw [lcm_insert]
    exact Nat.mod_lcm (h p (mem_insert_self ..)) (ih fun i hi => h _ (mem_insert_of_mem hi))

lemma common_gcd (pp : 0 < p) (pos : ∀ i ∈ S, 0 < d i)
    (h : ∀ i ∈ S, a ≡ b [MOD Nat.gcd p (d i)]) : a ≡ b [MOD Nat.gcd p (S.lcm d)] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert q S _ ih =>
    have rest := fun i (hi : i ∈ S) => pos i (mem_insert_of_mem hi)
    have sp : 0 < S.lcm d := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
      (fun i hi => (rest i hi).ne'))
    rw [lcm_insert]
    change a ≡ b [MOD Nat.gcd p (Nat.lcm (d q) (S.lcm d))]
    rw [gcd_lcm_left pp (pos q (mem_insert_self ..)) sp]
    exact Nat.mod_lcm (h q (mem_insert_self ..))
      (ih rest fun i hi => h _ (mem_insert_of_mem hi))

lemma compatible_iff (pos : ∀ i ∈ S, 0 < d i) :
    compatible S d u ↔ ∃ x, ∀ i ∈ S, x ≡ u i [MOD d i] := by
  constructor
  · intro ok
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert q S _ ih =>
      have sub (i : ℕ) (hi : i ∈ S) : i ∈ insert q S := mem_insert_of_mem hi
      have rest := fun i hi => pos i (sub i hi)
      obtain ⟨x,all⟩ := ih rest (fun i hi j hj => ok i (sub i hi) j (sub j hj))
      have hit : u q ≡ x [MOD Nat.gcd (d q) (S.lcm d)] :=
        common_gcd (pos q (mem_insert_self ..)) rest (fun i hi =>
          (ok q (mem_insert_self ..) i (sub i hi)).trans
            ((all i hi).symm.of_dvd (Nat.gcd_dvd_right ..)))
      obtain ⟨y,hq,hs⟩ := Nat.chineseRemainder' hit
      refine ⟨y,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|m
      · exact hq
      exact (hs.of_dvd (Finset.dvd_lcm m)).trans (all i m)
  rintro ⟨x,all⟩ i hi j hj
  exact ((all i hi).symm.of_dvd (Nat.gcd_dvd_left ..)).trans
    ((all j hj).of_dvd (Nat.gcd_dvd_right ..))

end
end LocalLaw
