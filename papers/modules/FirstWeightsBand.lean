import FirstWeightsModel

/-! Dividing by the bottom power in a dyadic band sends all tests
simultaneously to the first t positive powers. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}


lemma scale (B q i x : ℕ) : hit B (q+i) (2^q*x) ↔ hit B i x := by
  unfold hit
  rw [pow_add]
  constructor
  · rintro ⟨p,pr,o,l,a⟩
    have cop := ((modulus_odd B).pow_left q).of_dvd_right (divides ⟨pr,o⟩ l)
    exact ⟨p,pr,o,l,Nat.ModEq.cancel_left_of_coprime cop.symm a⟩
  rintro ⟨p,pr,o,l,a⟩
  exact ⟨p,pr,o,l,a.mul_left _⟩

lemma parse (B x : ℕ) (e : q+t=T) (lo : 2^q ≤ j) (hi : j < 2^(q+1)) :
    NoHit.upper B T 1 j (2^q*x) = flag (blocked B t x) := by
  rw [singles]
  apply congrArg flag
  apply propext
  constructor
  · intro h i ip le
    have ge : (2:ℕ)^(q+1) ≤ 2^(q+i) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (scale ..).mp (h (q+i) (by omega) (by omega) (hi.trans_le ge))
  intro h i _ le lt
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lo.trans_lt lt)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a.le
  exact (scale ..).mpr (h k (by omega) (by omega))

lemma band (B : ℕ) (e : q+t=T) (lo : 2^q ≤ j) (hi : j < 2^(q+1)) :
    NoHit.frequency B T 1 j = prediction B t := by
  rw [NoHit.frequency,prediction,NoHit.same,avg,avg]
  apply congrArg (fun y : ℝ => y / (modulus B:ℝ))
  symm
  refine DyadicEdge.permute (u:=fun x => 2^q*x) (modulus_pos B) ?_ ?_
  · intro i il k kl z
    exact (Nat.ModEq.cancel_left_of_coprime ((modulus_odd B).pow_left q).symm z).eq_of_lt_of_lt il kl
  intro i _
  rw [← NoHit.upper_mod _ _ _ (Nat.mod_modEq (2^q*i) (modulus B)).symm,parse B i e lo hi]
  rfl

lemma batch (B : ℕ) (e : q+(t+1)=T) :
    (∑ j ∈ range (2^(q+1)), NoHit.frequency B T 1 j) =
      (∑ j ∈ range (2^q), NoHit.frequency B T 1 j) + 2^q*prediction B (t+1) := by
  rw [pow_succ,Nat.mul_two,sum_range_add]
  apply congrArg (_ + ·)
  refine (sum_congr rfl (fun i hi => band B e (Nat.le_add_right _ _) ?_)).trans ?_
  · rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add_left (mem_range.mp hi) _
  rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat]

#print axioms band
#print axioms batch

end
end FirstWeights
