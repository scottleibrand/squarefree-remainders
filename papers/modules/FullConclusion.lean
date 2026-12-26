import FullForward
import FullFail

/-! The weakest single-weight approximation forces the strongest
simultaneous one. Failure can be witnessed inside any odd progression. -/
namespace FullScreen
open Finset Filter PowerStatement JointStatement FullStatement
open scoped Classical
noncomputable section

lemma once (ok : full) : minimal := by
  obtain ⟨B,bp,m⟩ := ok (1/2) (by norm_num)
  obtain ⟨C,cp,c⟩ := m (2/3) (by norm_num)
  refine ⟨B,bp,1/2,by norm_num,2/3,by norm_num,C,cp,fun X xp => le_trans ?_ (c X xp)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n h
  obtain ⟨x,odd,ht,lt⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨x,odd,1,le_rfl,ht,Or.inr ⟨B,le_rfl,?_⟩⟩
  intro valid
  exact lt.not_ge (sub_le_iff_le_add'.mpr valid.2.2.2)

lemma denies (d : catastrophic) : ¬minimal := by
  rintro ⟨B,bp,η,lt,paid⟩
  obtain ⟨D,b,dp,ev⟩ := d B bp η lt
  refine Slope.unsaved (b:=b) dp ?_ paid
  filter_upwards [ev] with n h eq
  obtain ⟨odd,ht,one,low⟩ := h eq
  exact ⟨odd,ht,by rw [one];linarith only [low]⟩

theorem necessary (ok : minimal) : finiteMass :=
  by_contradiction fun unb => denies (disaster unb) ok

#print axioms once
#print axioms denies
#print axioms necessary
end
end FullScreen

namespace FullStatement
open FullScreen

theorem result : conclusion :=
  ⟨⟨reliable,fun h => necessary (once h)⟩,⟨fun m => once (reliable m),necessary⟩,
   ⟨subfamilies,fun p m => denies (locally_bad p) (once (reliable m))⟩,
   ⟨disaster,fun d m => denies d (once (reliable m))⟩,
   fun g => reliable (mass_of_gap g)⟩

#print axioms result
end FullStatement
