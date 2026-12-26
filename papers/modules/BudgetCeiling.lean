import BudgetEnds
import BufferConclusion

/-! A previously proved positive share of blocks with low success gives
a strict numerical upper bound on each finite-budget criterion. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

open BufferStatement (below often gap)

lemma abundant {F : ℕ → Prop} {w : ℕ → ℕ} (samples : often w η)
    (N : ℕ) (inc : ∀ n : ℕ, N ≤ H n → below w η n → F n) : ¬rare F := by
  intro save
  obtain ⟨d,dense⟩ := samples
  obtain ⟨u,up,t⟩ := Force.room save d
  obtain ⟨m0,z⟩ := eventually_atTop.mp t
  let m := m0+N+1
  let h := m+d
  have test := z h (by unfold h m;omega) ∅ (by
    rw [weight,prod_empty]
    exact one_le_rpow (one_le_pow₀ (by norm_num)) up.le)
  rw [ShiftGap.modulus,prod_empty,Nat.cast_one,mul_one] at test
  have sub : (Ico (2^(m+d)) (2^(m+d+1))).filter (below w η) ⊆
      (Icc 1 (2^(h+2))).filter F := by
    intro n hn
    obtain ⟨v,s⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp v
    have ht : H n = m+d := Nat.log_eq_of_pow_le_of_lt_pow lo hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨s.1.pos,hi.le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold h;omega))⟩,inc n (by unfold m at ht;omega) s⟩
  have count : (2:ℝ)^m ≤ total F (2^(h+2)) := by
    unfold total
    exact_mod_cast (dense m).trans (card_le_card sub)
  have p : (2:ℝ)^(h-d-1) ≤ (2:ℝ)^m :=
    pow_le_pow_right₀ (by norm_num) (by unfold h;omega)
  linarith only [test,count,p,show 0 < (2:ℝ)^m by positivity]

lemma restrict (rp : 1 ≤ r) (ok : rare (BudgetStatement.right r a)) :
    a ≤ 8/π^2 - gap r := by
  by_contra! big
  obtain ⟨η,lo,hi⟩ := exists_between (by linarith only [big] : 8/π^2-a < gap r)
  have many := (BufferStatement.result.1 r rp η hi).2
  refine abundant many (2*r+1) ?_ ok
  rintro n h ⟨odd,_,lt⟩
  refine ⟨odd,h,?_⟩
  linarith only [lt,lo]

lemma ceiling (rp : 1 ≤ r) (fb : floorAt r b) : b ≤ 8/π^2 - gap r := by
  by_contra! big
  obtain ⟨c,lo,hi⟩ := exists_between big
  exact lo.not_ge (restrict rp (late rp hi fb))

lemma strict (rp : 1 ≤ r) (fb : floorAt r b) : b < 8/π^2 :=
  (ceiling rp fb).trans_lt (sub_lt_self _ (by unfold gap;split <;> positivity))

#print axioms abundant
#print axioms restrict
#print axioms ceiling
#print axioms strict
end
end Budget
