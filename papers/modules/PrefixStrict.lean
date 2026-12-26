import PrefixSecond

/-! A known finite obstruction supplies a uniform gap at every larger cutoff, even if further obstructed residues appear. -/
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

open NoHit (possible silent bottom frequency bracketed)
open ZeroStatement (earlyModel lateModel loss)
open Real
variable {q : ℕ}

lemma below (C r : ℕ) : bottom C r ≤ 1-8/π^2 := by
  let s := slots r
  have a (x) : silent C r (x+value s) ≤ flag (NoHit.alarm 0 C x) := by
    by_cases f : NoHit.alarm 0 C x
    · rw [yes f];exact flag_le_one _
    have good : possible C r (x+value s) := by
      refine ⟨s,slots_card r,fun _ m => (slots_mem.mp m).1,fun p pr o l e => ?_⟩
      have z : x ≡ 0 [MOD p^2] := Nat.ModEq.add_right_cancel' (value s) (by
        rw [zero_add];exact e.symm)
      exact f ⟨p,pr.pos,PrimeLaw.member.mpr ⟨o,l,pr⟩,Nat.modEq_zero_iff_dvd.mp z⟩
    rw [silent,no (not_not.mpr good)]
    exact nn _
  have per (x) : silent C r x = silent C r (x%modulus C) := by
    rw [silent,silent,NoHit.poss_eq r (Nat.mod_modEq _ _)]
  have b : bottom C r ≤ DyadicLaw.avg (modulus C) (fun x => flag (NoHit.alarm 0 C x)) := by
    rw [NoHit.bottom,DyadicLaw.avg,DyadicLaw.avg,← rotate _ (modulus_pos C) per (value s)]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => a i) (by positivity)
  have z : PrimeLawStatement.retain 0 = 1 := by
    simp [PrimeLawStatement.retain,PrimeLawStatement.roster]
  rw [NoHit.alarm_avg,(PrimeLaw.finite_error (Nat.zero_le C)).1,z,div_one] at b
  exact b.trans (sub_le_sub_left (PrimeLaw.floor C) _)

lemma half (c : ¬possible B r x) (le : B ≤ C) (cy : cycle C T)
    (len : q+1=(r+1)*T) (room : r*T < q) :
    1-bottom C r ≤ 2*(modulus B:ℝ) * (bottom C r-lateModel C T r) := by
  let F := frequency C (q+1) (r+1)
  let Q := (modulus B:ℝ)
  let s := bottom C r
  have line (j : ℕ) (l : j ∈ range (2^q)) :
      1-s ≤ Q * (2*s-(F j + F (2^q+j))) := by
    have a := double c le cy room (mem_range.mp l)
    have z := (NoHit.cap cy len (show 2^q+j < 2^(q+1) by
      rw [pow_succ];have := mem_range.mp l;omega)).1
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold F s
    linarith only [z]
  have z := sum_le_sum line
  rw [sum_scale,size,card_range,← mul_sum,sum_sub_distrib,sum_scale,size,card_range,
    sum_add_distrib,Nat.cast_pow,Nat.cast_ofNat] at z
  rw [NoHit.late_eq,← len,DyadicLaw.avg,pow_succ,Nat.mul_two,sum_range_add,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  change 1-s ≤ 2*Q * (s-((∑ j ∈ range (2^q), F j) + ∑ j ∈ range (2^q), F (2^q+j)) /
    ((2:ℝ)^q+2^q))
  have m := mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (by norm_num : (0:ℝ)<2) q)
  rw [← two_mul,sub_div' m.ne',← mul_div_assoc,le_div_iff₀ m]
  linarith only [z]

lemma quantitative (c : ¬possible B r x) (s : bracketed r a z) :
    8/π^2 ≤ 1-a ∧ 1-a ≤ 2*(modulus B:ℝ)*(a-z) := by
  constructor
  · refine le_of_forall_pos_le_add (fun ε ep => ?_)
    obtain ⟨C,l,u⟩ := (NoHit.small ep).exists
    have e := (s C _ l (common_cycle C)).2.1
    rw [NoHit.early_eq (common_cycle _)] at e
    linarith only [e,u,below C r]
  refine le_of_forall_pos_le_add (fun ε ep => ?_)
  let Q := (modulus B:ℝ)
  have p : 0 < 2*Q := mul_pos (by norm_num) (Nat.cast_pos.mpr (modulus_pos B))
  obtain ⟨C,⟨low,u⟩,l,v⟩ := ((NoHit.small (div_pos ep p)).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop 3))).exists
  have cy := common_cycle C
  let T := (modulus C).totient
  have enough : 2 ≤ T := by
    have m := cy.2 3 Nat.prime_three (by decide) v
    have tp : 0 < T := cy.1
    by_contra! ne
    rw [show (modulus C).totient = 1 from (show T=1 by omega)] at m
    exact (by decide : ¬(2:ℕ)^1 ≡ 1 [MOD 3^2]) m
  have y := half (T:=T) (q:=r*T+(T-1)) c l cy
    (by rw [Nat.succ_mul];omega) (by omega)
  have b := s C _ low cy
  rw [NoHit.early_eq cy] at b
  have u' := (lt_div_iff₀ p).mp u
  have g := mul_le_mul_of_nonneg_left b.1 p.le
  have h := mul_le_mul_of_nonneg_left b.2.2.2 p.le
  unfold Q at *
  linarith only [y,b.1,u',g,h]

#print axioms quantitative

end
end Stopping
