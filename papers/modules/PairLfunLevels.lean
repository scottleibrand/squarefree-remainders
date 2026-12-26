import PairLfunCounts

/-! Each degree n monic polynomial has exactly n markers when
counted through any common cutoff ≥ n. This is the counting form
of the logarithmic derivative identity. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P Q : (ZMod p)[X]} {n d : ℕ}

def level (P : (ZMod p)[X]) (d : ℕ) :=
  letI : Fintype (GaloisField p d) := Fintype.ofFinite _
  (marks (GaloisField p d) P).card

lemma level_one (d : ℕ) : level (1 : (ZMod p)[X]) d = 0 := by
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
  exact (congrArg card (marks_one (F:=ZMod p) (GaloisField p d))).trans card_empty

lemma level_add {m : ℕ} (mp : P.Monic) (ip : Irreducible P)
    (lo : P^m ∣ Q) (hi : ¬P^(m+1) ∣ Q) (dp : 0 < d) :
    level (P*Q) d = level Q d + if d = (m+1)*P.natDegree then P.natDegree else 0 := by
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
  have h := marks_add (GaloisField p d) mp ip lo hi
  rw [GaloisField.finrank p dp.ne'] at h
  exact h

lemma moments_add (mp : P.Monic) (ip : Irreducible P) (mq : Q.Monic)
    (up : (P*Q).natDegree ≤ n) :
    ∑ d ∈ Icc 1 n, level (P*Q) d = (∑ d ∈ Icc 1 n, level Q d) + P.natDegree := by
  obtain ⟨m,lo,hi⟩ := gap_exists ip mq.ne_zero
  have dv : P^(m+1) ∣ P*Q := by rw [pow_succ']; exact mul_dvd_mul_left _ lo
  have top := (natDegree_le_of_dvd dv (mp.mul mq).ne_zero).trans up
  rw [natDegree_pow] at top
  have inside : (m+1)*P.natDegree ∈ Icc 1 n :=
    mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) ip.natDegree_pos,top⟩
  rw [sum_congr rfl (g:=fun d => level Q d +
      if d = (m+1)*P.natDegree then P.natDegree else 0)
    (fun d hd => level_add mp ip lo hi (mem_Icc.mp hd).1),
    sum_add_distrib,sum_ite_eq',ite_eq_left inside]

theorem marker_total (mp : P.Monic) (up : P.natDegree ≤ n) :
    ∑ d ∈ Icc 1 n, level P d = P.natDegree := by
  induction P using (measure (fun R : (ZMod p)[X] => R.natDegree)).wf.induction with
  | h P ih =>
    by_cases one : IsUnit P
    · rw [mp.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit one)]
      simp [level_one]
    obtain ⟨R,mr,ir,Q,eq⟩ := exists_monic_irreducible_factor P one
    subst P
    have mq := Monic.of_mul_monic_left mr mp
    have deg := natDegree_mul mr.ne_zero mq.ne_zero
    have less : Q.natDegree < (R*Q).natDegree := by
      rw [deg]
      exact Nat.lt_add_of_pos_left ir.natDegree_pos
    rw [moments_add mr ir mq up,ih Q less mq (less.le.trans up),deg,add_comm]


#print axioms marker_total
end
end PairLfun
