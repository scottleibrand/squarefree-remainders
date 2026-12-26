import SpreadSlope

/-! Reduction modulo p. Every element with nonzero reduction is a unit.
A full set of representatives necessarily has a nontrivial carry. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev Sq (p : ℕ) := ZMod (p^2)

def red (p : ℕ) : Sq p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

lemma unit_of_red {z : Sq p} (h : red p z ≠ 0) : IsUnit z := by
  have np : ¬p ∣ z.val := by
    intro dvd
    apply h
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact dvd
  have co := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr np).symm
  rw [← ZMod.natCast_zmod_val z,ZMod.isUnit_iff_coprime]
  exact co.pow_right _

lemma kill_red {z w : Sq p} (hz : red p z = 0) (hw : red p w = 0) :
    z*w = 0 := by
  have get (v : Sq p) (h : red p v = 0) : p ∣ v.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast (red p),ZMod.natCast_zmod_val]
    exact h
  rw [← ZMod.natCast_zmod_val z,← ZMod.natCast_zmod_val w,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (pow_two p)).trans (Nat.mul_dvd_mul (get _ hz) (get _ hw))

lemma mul_cancel {z w : Sq p} (nz : z ≠ 0) (h : z*w = 0) : red p w = 0 := by
  by_contra ne
  obtain ⟨v,hv⟩ := (unit_of_red ne).exists_right_inv
  apply nz
  calc
    _ = z*(w*v) := by rw [hv,mul_one]
    _ = 0 := by rw [← mul_assoc,h,zero_mul]

lemma generated {P : ZMod p → Prop} (start : P 0)
    (step : ∀ x, P x → P (x+1)) : ∀ x, P x := by
  have all (a : ℕ) : P (a:ZMod p) := by
    induction a with
    | zero => simpa
    | succ a ih => simpa using step a ih
  exact fun x => ZMod.natCast_zmod_val x ▸ all x.val

lemma carry (g : ZMod p → Sq p) (sec : ∀ x, red p (g x) = x) :
    ∃ x y, g x + g y ≠ g (x+y) := by
  by_contra! add
  have z : g 0 = 0 := by simpa using add 0 0
  have nat (k : ℕ) : g (k:ZMod p) = (k:Sq p)*g 1 := by
    induction k with
    | zero => simp [z]
    | succ k ih => rw [Nat.cast_succ,← add,ih,Nat.cast_succ,add_mul,one_mul]
  have eq := nat p
  rw [show (p:ZMod p) = 0 by simp,z] at eq
  have np : (p:Sq p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    have pr : p.Prime := Fact.out
    exact Nat.not_dvd_of_pos_of_lt pr.pos (by nlinarith [pr.two_le])
  have := mul_cancel np eq.symm
  rw [sec] at this
  exact one_ne_zero this

lemma rep_inj {z : Sq p} (nz : z ≠ 0) (zero : red p z = 0)
    (g : ZMod p → Sq p) (sec : ∀ x, red p (g x) = x) :
    Function.Injective (fun x : ZMod p × ZMod p => g x.1 + z*g x.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change g a + z*g b = g c + z*g d at e
  have eq := congrArg (red p) e
  simp only [map_add,map_mul,sec,zero,zero_mul,add_zero] at eq
  subst c
  have t := mul_cancel nz (show z*(g b - g d) = 0 by
    rw [mul_sub,add_left_cancel e,sub_self])
  rw [map_sub,sec,sec,sub_eq_zero] at t
  rw [t]

lemma rep_surj {z : Sq p} (nz : z ≠ 0) (zero : red p z = 0)
    (g : ZMod p → Sq p) (sec : ∀ x, red p (g x) = x) :
    Function.Surjective (fun x : ZMod p × ZMod p => g x.1 + z*g x.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rep_inj nz zero g sec,by rw [Fintype.card_prod,ZMod.card,ZMod.card,pow_two]⟩ |>.2

end
end Spread
