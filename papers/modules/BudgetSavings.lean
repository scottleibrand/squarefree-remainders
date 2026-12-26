import BudgetStatement
import SlopeRate

/-! A finite union of exceptional sets with power savings has one power
saving. None of the individual exponents needs to be specified. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

abbrev rare (F : ℕ → Prop) := saving (total F)

variable {F G : ℕ → Prop}

lemma smaller (f : rare F) (sub : ∀ n, G n → F n) : rare G := by
  obtain ⟨e,lt,C,cp,u⟩ := f
  refine ⟨e,lt,C,cp,fun X xp => le_trans ?_ (u X xp)⟩
  exact Nat.cast_le.mpr (card_le_card (fun n m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,sub n (mem_filter.mp m).2⟩))

lemma both (f : rare F) (g : rare G) : rare (fun n => F n ∨ G n) := by
  obtain ⟨e,lt,C,cp,u⟩ := f
  obtain ⟨d,le,D,dp,v⟩ := g
  refine ⟨max e d,max_lt lt le,C+D,by positivity,fun X xp => ?_⟩
  have h : total (fun n => F n ∨ G n) X ≤ total F X + total G X := by
    generalize eq : (fun n => F n ∨ G n) = Q
    rw [total,total,total,← Nat.cast_add,Nat.cast_le]
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro n m
    obtain ⟨i,t⟩ := mem_filter.mp m
    rw [← eq] at t
    exact mem_union.mpr (t.imp (fun a => mem_filter.mpr ⟨i,a⟩) (fun a => mem_filter.mpr ⟨i,a⟩))
  have one : (1:ℝ) ≤ X := by exact_mod_cast xp
  rw [add_mul]
  exact h.trans (add_le_add
    ((u X xp).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le one (le_max_left ..)) cp.le))
    ((v X xp).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le one (le_max_right ..)) dp.le)))

lemma collect (s : Finset ℕ) (B : ℕ → ℕ → Prop) (u : ∀ j ∈ s, rare (B j)) :
    rare (fun n => ∃ j ∈ s, B j n) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by norm_num,1,by norm_num,fun X _ => ?_⟩
    simp [total]
  | @insert j t _ ih =>
    have a := u j (mem_insert_self ..)
    have b := ih fun i m => u i (mem_insert_of_mem m)
    apply smaller (both a b)
    rintro n ⟨i,m,y⟩
    rcases mem_insert.mp m with e|m
    · exact Or.inl (e ▸ y)
    exact Or.inr ⟨i,m,y⟩

lemma interior_rare (f : few F) : rare F := by
  obtain ⟨C,cp,u⟩ := f (2/3-423/709) (by norm_num)
  refine ⟨2/3,by norm_num,C,cp,fun X xp => ?_⟩
  have h := u X xp
  rw [add_sub_cancel,show Ioc 0 X = Icc 1 X by ext n;rw [mem_Ioc,mem_Icc];omega] at h
  exact h

lemma bands {C β : ℝ} (cp : 0 < C) (bp : 0 < β) (lt : β < 1)
    (step : ∀ᶠ L : ℕ in atTop, band F L ≤ C*((2:ℝ)^L)^β) : rare F :=
  ⟨β,lt,Slope.global cp bp step⟩

#print axioms smaller
#print axioms both
#print axioms collect
#print axioms interior_rare
#print axioms bands
end
end Budget
