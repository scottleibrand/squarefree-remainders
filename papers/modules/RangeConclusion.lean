import RangeEdge
import PlusAll
import BoundarySharp

namespace RangeStatement
open Finset Real JointStatement PowerStatement Representation
open scoped Classical
noncomputable section

theorem necessary : obstruction := by
  refine ⟨endpoint,?_⟩
  intro K few
  obtain ⟨C,cp,h⟩ := few (2/3-423/709) (by norm_num)
  obtain ⟨a,ha⟩ := exists_nat_gt C
  let b := a+K
  let m := 3*b+8
  let X := 2^(m+4)
  have xp : 0 < X := by unfold X;positivity
  have t := h X xp
  rw [show (423:ℝ)/709+(2/3-423/709)=2/3 by ring] at t
  have s : (range (2^m)).image (sample m) ⊆
      (Ioc 0 X).filter (miss (fun _ _ => 8/π^2) K 1 (1/10)) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have lt := mem_range.mp hi
    obtain ⟨odd,height,up⟩ := dyadic lt
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨odd.pos,up.le⟩,
      m+2,by unfold m b;omega,?_,Or.inr (endpoint m i lt).2.2⟩
    rw [height]
  have bound := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card s)).trans t
  have inj : Function.Injective (sample m) := by intro i j eq;unfold sample at eq;omega
  rw [card_image_of_injective _ inj,card_range] at bound
  have e : (X:ℝ)^((2:ℝ)/3) = ((2:ℝ)^(b+4))^2 := by
    have g : X = (2^(b+4))^3 := by
      unfold X m
      rw [← pow_mul,show 3*b+8+4=(b+4)*3 by omega]
    rw [g,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*(2/3)=↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [e,Nat.cast_pow,Nat.cast_ofNat,show m=b+(b+4)*2 by unfold m;omega,
    pow_add,pow_mul] at bound
  have too : C < (2:ℝ)^b := ha.trans (by
    exact_mod_cast (show a < 2^b from lt_of_le_of_lt (Nat.le_add_right ..) Nat.lt_two_pow_self))
  exact too.not_ge (le_of_mul_le_mul_right bound (by positivity))

lemma translate (F : ℕ → ℕ → ℝ) (K J : ℕ) (η : ℝ) (n : ℕ) :
    miss F K J η n ↔ ∃ k ≥ K, k+J ≤ Nat.log 2 n ∧
      (JointCounts.admissible k n = 0 ∨ η < |JointCounts.proportion k n - F k n|) := by
  simp only [miss,fraction,same]
  rfl

theorem uniform : interior := by
  intro η ep
  obtain ⟨K,kp,b⟩ := PlusRow.all ep
  exact ⟨K,kp,negligible_mono b fun n h => (translate ..).mp h⟩

theorem profiles : withProfile := by
  obtain ⟨K,kp,per,_⟩ := PowerCounts.distribution
  obtain ⟨L,_,ok⟩ := PlusRow.profiles
  refine ⟨max K L,kp.trans_le (le_max_left ..),PowerCounts.profile,?_,?_,?_,?_⟩
  · intro η ep
    obtain ⟨B,h⟩ := per η ep
    exact ⟨B,fun b hb T cy k hk => h b hb T cy k ((le_max_left ..).trans hk)⟩
  · intro η ep
    obtain ⟨B,h⟩ := per η ep
    refine ⟨4*modulus B,mul_pos (by decide) (modulus_pos B),
      PowerCounts.finiteProfile B (modulus B).totient,fun k hk n hn =>
        ⟨PowerCounts.period hn ..,h B le_rfl _ (common_cycle _) k ((le_max_left ..).trans hk) n hn⟩⟩
  · intro η ep
    obtain ⟨J,_,a⟩ := PowerCounts.many η ep
    exact ⟨J,fun k hk => (a k hk).1⟩
  intro η ep
  obtain ⟨J,jp,b⟩ := ok η ep
  refine ⟨J,jp,negligible_mono b ?_⟩
  intro n t
  obtain ⟨k,hk,l,x⟩ := (translate ..).mp t
  exact ⟨k,(le_max_right ..).trans hk,l,x⟩

theorem result : conclusion :=
  ⟨uniform,profiles,necessary,JointStatement.result,WeightStatement.result⟩

#print axioms necessary
#print axioms result
end
end RangeStatement
