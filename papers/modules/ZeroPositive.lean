import ZeroCompare

/-! Positive zero frequency is equivalent to one finite obstruction. No quantitative form of a one-power conjecture is assumed. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open ZeroStatement (earlyModel lateModel loss obstructs)

variable {a₁ b₁ : ℝ}

lemma blocked : obstructs r ↔ ∃ B x, 2 ≤ B ∧ ¬possible B r x := by
  constructor
  · rintro ⟨B,x,f⟩
    refine ⟨max B 2,x,le_max_right ..,?_⟩
    rintro ⟨s,len,pos,z⟩
    obtain ⟨p,pr,odd,le,e⟩ := f s len pos
    exact z p pr odd (le.trans (le_max_left ..)) e
  rintro ⟨B,x,_,g⟩
  refine ⟨B,x,fun s len pos => ?_⟩
  by_contra ne
  exact g ⟨s,len,pos,fun p pr odd le e => ne ⟨p,pr,odd,le,e⟩⟩

lemma bottom_pos (B r : ℕ) : 0 < bottom B r ↔ ∃ x, ¬possible B r x := by
  have p := modulus_pos B
  constructor
  · intro u
    by_contra! all
    have z (x : ℕ) : silent B r x = 0 := no (not_not.mpr (all x))
    simp only [bottom,avg,z,sum_const_zero,zero_div,lt_self_iff_false] at u
  rintro ⟨x,b⟩
  have z : ¬possible B r (x%modulus B) :=
    fun t => b ((poss_eq _ (Nat.mod_modEq _ _)).mp t)
  refine div_pos (sum_pos' (fun _ _ => nn _) ⟨x%modulus B,
    mem_range.mpr (Nat.mod_lt _ p),?_⟩) (by positivity)
  rw [silent,yes z]
  exact zero_lt_one

lemma finite_iff (c : bracketed r a₁ b₁) : 0 < a₁ ↔ obstructs r := by
  rw [blocked]
  constructor
  · intro p
    obtain ⟨B,low,v⟩ := (small p).exists
    have bound := (c B _ low (common_cycle B)).2.1
    rw [early_eq (common_cycle _)] at bound
    obtain ⟨x,u⟩ := (bottom_pos B r).mp (by linarith only [v,bound])
    exact ⟨B,x,low,u⟩
  rintro ⟨B,x,low,y⟩
  have g := (c B _ low (common_cycle B)).1
  rw [early_eq (common_cycle _)] at g
  exact ((bottom_pos B r).mpr ⟨x,y⟩).trans_le g

lemma limits_order (c : bracketed r a₁ b₁) : a₁/2^(r+1) ≤ b₁ ∧ b₁ ≤ a₁ := by
  constructor
  · apply le_of_forall_pos_le_add
    intro ε ep
    obtain ⟨B,low,sm⟩ := (small (show 0 < ε * 2^(r+1) by positivity)).exists
    have u := c B _ low (common_cycle B)
    have w := (compare (common_cycle B) r).1.trans u.2.2.1
    rw [div_le_iff₀ (by positivity)] at w ⊢
    linarith only [sm,w,u.2.1]
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨B,low,sm⟩ := (small ep).exists
  have u := c B _ low (common_cycle B)
  exact u.2.2.2.trans (add_le_add ((compare (common_cycle B) r).2.trans u.1) sm.le)

theorem limits : ZeroStatement.limits := by
  intro r _
  obtain ⟨a,b,ha,hb,c⟩ := exists_limits r
  obtain ⟨l,u⟩ := limits_order c
  exact ⟨a,b,ha,hb,c,l,u,finite_iff c,
    ⟨fun p => (finite_iff c).mp (p.trans_le u),
      fun e => (div_pos ((finite_iff c).mpr e) (by positivity)).trans_le l⟩⟩

#print axioms limits

end
end NoHit
