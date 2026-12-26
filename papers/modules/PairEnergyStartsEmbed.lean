import PairEnergyStartsBase

/-! Each of the Z consecutive integral starts embeds the whole
part in the same positive interval. The exact affine identity is
available for transferring the inverse-square and shape tests. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z l f d x y l' f' d' : ℕ}

lemma embed_eq (pr : 1 < l) (co : q.Coprime l)
    (part : tag q l x = f) (d : ℕ) :
    l*embed q l f d x + f*q = x + l*start q l f d := by
  have h := tag_mod pr co x
  rw [part] at h
  have low := (start_bounds (Nat.zero_lt_one.trans pr) q f d).1
  have bound : f*q ≤ x+l*start q l f d := by omega
  have dv : l ∣ x + l*start q l f d - f*q :=
    (Nat.modEq_iff_dvd' bound).mp (h.symm.trans (by simp [Nat.ModEq]))
  rw [embed,Nat.mul_div_cancel' dv,Nat.sub_add_cancel bound]

lemma embed_mod (pr : 1 < l) (co : q.Coprime l)
    (part : tag q l x = f) (d : ℕ) :
    l*embed q l f d x ≡ x + l*start q l f d [MOD q] := by
  rw [← embed_eq pr co part d]
  simp [Nat.ModEq]

lemma embed_inj (pr : 1 < l) (co : q.Coprime l)
    (tx : tag q l x = f) (ty : tag q l y = f)
    (eq : embed q l f d x = embed q l f d y) : x = y := by
  have h := embed_eq pr co tx d
  rw [eq,embed_eq pr co ty d] at h
  exact Nat.add_right_cancel h.symm

lemma embed_mem (pr : 1 < l) (co : q.Coprime l) (lo : Q < l) (dx : d < Z)
    (hx : x ∈ Icc 1 (Q*Z)) (part : tag q l x = f) :
    embed q l f d x ∈ Icc 1 (2*Z) := by
  have eq := embed_eq pr co part d
  obtain ⟨low,high⟩ := start_bounds (Nat.zero_lt_one.trans pr) q f d
  obtain ⟨xp,top⟩ := mem_Icc.mp hx
  refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_,?_⟩
  · intro zero
    rw [zero,mul_zero] at eq
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_one.trans pr)
  linarith only [eq,high,top,Nat.mul_le_mul_right Z lo.le,
    Nat.mul_le_mul_left l (Nat.succ_le_of_lt dx)]

lemma embed_diff (pr : 1 < l) (co : q.Coprime l)
    (tx : tag q l x = f) (ty : tag q l y = f) (d : ℕ) :
    l*embed q l f d x + y = l*embed q l f d y + x := by
  have a := embed_eq pr co tx d
  have b := embed_eq pr co ty d
  omega

#print axioms embed_eq
#print axioms embed_mem
#print axioms embed_inj
#print axioms embed_mod
#print axioms embed_diff
end
end PairEnergy
