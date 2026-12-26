import EdgeMirror

/-! Each desired profile value occurs on a positive share of every sufficiently long binary interval for the finite predictor. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement
open Buffer (window negative in_block)
variable {P Q : ℕ → Prop} {N b : ℕ}
def many (Q : ℕ → Prop) := ∃ d : ℕ, ∀ m : ℕ, 2^m ≤
    ((Ico (2^(m+d)) (2^(m+d+1))).filter Q).card

lemma avoid (samples : many Q) (f : few P) : ∃ n, Q n ∧ ¬P n := by
  by_contra! bad
  obtain ⟨d,dense⟩ := samples
  obtain ⟨C,_,cost⟩ := f (2/3-423/709) (by norm_num)
  obtain ⟨a,ha⟩ := exists_nat_gt C
  let b := a+1
  let m := b+(b+d+1)*2
  let X := 2^(m+d+1)
  have xp : 0 < X := by unfold X;positivity
  have u := cost X xp
  rw [show (423:ℝ)/709+(2/3-423/709)=2/3 by ring] at u
  have sub : (Ico (2^(m+d)) X).filter Q ⊆ (Ioc 0 X).filter P := by
    intro n hn
    obtain ⟨h,s⟩ := mem_filter.mp hn
    obtain ⟨low,high⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_lt_of_le (by positivity) low,high.le⟩,bad n s⟩
  have bound := (Nat.cast_le (α:=ℝ) |>.mpr ((dense m).trans (card_le_card sub))).trans u
  have e : (X:ℝ)^((2:ℝ)/3) = ((2:ℝ)^(b+d+1))^2 := by
    have t : X = (2^(b+d+1))^3 := by
      unfold X
      rw [← pow_mul,show m+d+1=(b+d+1)*3 by unfold m;omega]
    rw [t,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*(2/3)=↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [e,Nat.cast_pow,Nat.cast_ofNat,show m=b+(b+d+1)*2 by rfl,pow_add,pow_mul] at bound
  have too : C < (2:ℝ)^b := ha.trans (by
    exact_mod_cast (show a < 2^b from lt_of_le_of_lt (Nat.le_add_right ..) Nat.lt_two_pow_self))
  exact too.not_ge (le_of_mul_le_mul_right bound (by positivity))


def realizes (B T r b N : ℕ) (g : ℕ → ℕ) (n : ℕ) :=
  Odd n ∧ N ≤ H n ∧ prediction B T (g (H n)) n = model B T r b

lemma at_start (bo : Odd b) (B T r N : ℕ) :
    many (realizes B T r b N (fun _ => r)) := by
  let M := modulus B
  let d := 2*M+b+N+2*r+1
  have big : 2*M+b < 2^d := lt_of_le_of_lt (by unfold d;omega) Nat.lt_two_pow_self
  refine ⟨d,fun m => ?_⟩
  let h := m+d
  have nh : N+2*r+1 ≤ h := by unfold h d;omega
  obtain ⟨f,inj,terms⟩ := window (modulus_pos B) bo big m (2^h)
  refine in_block inj fun i li => ?_
  obtain ⟨lo,up,odd,congr⟩ := terms i li
  have high : f i < 2^(h+1) := by change _ < 2^h+2^h at up;rw [pow_succ];omega
  have ht : H (f i) = h := Nat.log_eq_of_pow_le_of_lt_pow lo high
  refine ⟨lo,high,odd,by omega,?_⟩
  change prediction B T r (f i) = _
  rw [formula _ _ _ _ (by omega),estimate,ite_eq_left (by omega : 2*r ≤ H (f i))]
  exact periodic congr _ _

lemma at_end (bo : Odd b) (B T r N : ℕ) :
    many (realizes B T r b N (fun h => h-(r+1))) := by
  let M := modulus B
  obtain ⟨a,ao,dv⟩ := negative (modulus_pos B) bo
  let d := 2*M+a+N+2*r+3
  have big : 2*M+a < 2^d := lt_of_le_of_lt (by unfold d;omega) Nat.lt_two_pow_self
  refine ⟨d+r+1+1,fun m => ?_⟩
  let h := m+(d+r+1)
  have nh : N+2*r+3 ≤ h := by unfold h d;omega
  have eq : m+(d+r+1+1) = h+1 := by unfold h;omega
  rw [eq]
  obtain ⟨f,inj,terms⟩ := window (modulus_pos B) ao big m 0
  let g := fun i => 2^(h+1)+f i
  have gi : Function.Injective g := fun _ _ e => inj (Nat.add_left_cancel e)
  refine in_block gi fun i li => ?_
  obtain ⟨_,up,odd,congr⟩ := terms i li
  rw [zero_add] at up
  have small : f i ≤ 2^(h-r-1) := by rw [show h-r-1=m+d by unfold h;omega];exact up.le
  have lo : 2^(h+1) ≤ g i := Nat.le_add_right ..
  have high : g i < 2^(h+1+1) := by
    have l := up.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show m+d ≤ h+1 by unfold h;omega))
    rw [pow_succ _ (h+1)]
    unfold g
    omega
  have ht : H (g i) = h+1 := Nat.log_eq_of_pow_le_of_lt_pow lo high
  have go : Odd (g i) := by unfold g;rw [pow_succ];exact (even_two.mul_left _).add_odd odd
  have dvd := Nat.modEq_zero_iff_dvd.mp (((congr.add_right 2).add_right b).trans dv.modEq_zero_nat)
  refine ⟨lo,high,go,by omega,?_⟩
  change prediction B T (H (g i)-(r+1)) (g i) = _
  rw [ht,show h+1-(r+1)=h-r by omega]
  exact (single go ht (by omega) small rfl B T (by omega)).trans (reflect dvd T r)

#print axioms avoid
#print axioms at_start
#print axioms at_end
end
end EdgeLaw
