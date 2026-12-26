import PairCRTStatement
import Mathlib.Tactic.Ring

/-! The autocorrelation of a range has nonnegative transform.
Orthogonality on the subgroup e∣c works for arbitrary range lengths. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

def amp (L : ℕ) (c : ZMod N) : ℝ :=
  ‖∑ a ∈ range L, ZMod.stdAddChar (c*(a:ZMod N))‖^2

lemma amp_pos (L : ℕ) (c : ZMod N) : 0 ≤ amp L c := sq_nonneg _

lemma amp_eq (L : ℕ) (c : ZMod N) :
    (amp L c:ℂ) = ∑ a ∈ range L, ∑ b ∈ range L, ZMod.stdAddChar (c*((b:ZMod N)-(a:ZMod N))) := by
  rw [amp, ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm,map_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  ring

def freq (N e : ℕ) [NeZero N] := univ.filter (fun c : ZMod N => e ∣ c.val)

lemma projection (de : e ∣ N) (c : ZMod N) :
    c ∈ freq N e ↔ ZMod.castHom de (ZMod e) c = 0 := by
  simp only [freq,mem_filter,mem_univ,true_and,ZMod.castHom_apply,ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff]

lemma count_freq (de : e ∣ N) : (freq N e).card ≤ N/e := by
  have ep := Nat.pos_of_dvd_of_pos de (NeZero.pos N)
  apply le_trans _ (card_range (N/e)).le
  apply card_le_card_of_injOn (fun c : ZMod N => c.val/e)
  · intro c _
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul ep, Nat.div_mul_cancel de]
    exact c.val_lt
  · intro a ha b hb h
    have h' := congrArg (fun n => e*n) h
    dsimp only at h'
    have ma : e ∣ a.val := (mem_filter.mp (show a ∈ freq N e from ha)).2
    have mb : e ∣ b.val := (mem_filter.mp (show b ∈ freq N e from hb)).2
    rw [Nat.mul_div_cancel' ma,Nat.mul_div_cancel' mb] at h'
    exact ZMod.val_injective _ h'

lemma off (de : e ∣ N) (s : ZMod N) (nz : (e:ZMod N)*s ≠ 0) :
    ∑ c ∈ freq N e, ZMod.stdAddChar (c*s) = 0 := by
  let ψ := ZMod.stdAddChar (N:=N)
  have tr : ∑ c ∈ freq N e, ψ (c*s) =
      ∑ c ∈ freq N e, ψ ((c+e)*s) := by
    symm
    refine sum_equiv (Equiv.addRight (e:ZMod N)) ?_ (fun _ _ => rfl)
    intro c
    simp only [projection de,Equiv.coe_addRight,map_add,map_natCast,ZMod.natCast_self,add_zero]
  simp only [add_mul,AddChar.map_add_eq_mul,← sum_mul] at tr
  have ne : ψ (e*s) ≠ 1 := by
    rw [← ψ.map_zero_eq_one]
    exact fun eq => nz (ZMod.injective_stdAddChar eq)
  exact (mul_eq_zero.mp (show (∑ c ∈ freq N e, ψ (c*s))*(ψ (e*s)-1)=0 by
    rw [mul_sub,mul_one,← tr, sub_self])).resolve_right (sub_ne_zero.mpr ne)

lemma orth (de : e ∣ N) (a b : ℕ) :
    ∑ c ∈ freq N e, ZMod.stdAddChar (c*((b:ZMod N)-(a:ZMod N))) =
      if b % (N/e) = a % (N/e) then ((freq N e).card:ℂ) else 0 := by
  have ep := Nat.pos_of_dvd_of_pos de (NeZero.pos N)
  split_ifs with eq
  · have div : ((N/e:ℕ):ℤ) ∣ (b:ℤ)-a := by
      have mod : (b:ZMod (N/e)) = a := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr eq
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mod,sub_self]
    have each (c) (m : c ∈ freq N e) : c*((b:ZMod N)-(a:ZMod N)) = 0 := by
      have l : (e:ℤ) ∣ c.val := by exact_mod_cast ((mem_filter.mp m).2 : e ∣ c.val)
      have z := Int.mul_dvd_mul l div
      rw [← Nat.cast_mul,Nat.mul_div_cancel' de,← ZMod.intCast_zmod_eq_zero_iff_dvd] at z
      simpa using z
    rw [sum_congr rfl (fun c m => congrArg ZMod.stdAddChar (each c m))]
    simp
  apply off de
  intro z
  rw [mul_sub,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff'] at z
  have m : e*b ≡ e*a [MOD e*(N/e)] := by rw [Nat.mul_div_cancel' de];exact z
  exact eq (Nat.ModEq.mul_left_cancel' ep.ne' m)

#print axioms orth
end
end PairFourier
