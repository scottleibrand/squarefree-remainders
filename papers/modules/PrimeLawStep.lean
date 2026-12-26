import PrimeLawCRT

namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement
open scoped Classical
noncomputable section
variable {A B : ℕ}

lemma const (B : ℕ) (E : Event) (P : Prop) [Decidable P]
    (h : ∀ x : ZMod (period B), test B E x ↔ P) :
    model B E = if P then 1 else 0 := by
  have eq : test B E = fun _ => P := funext fun _ => propext (h _)
  have m : 0 < (period B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  unfold model
  by_cases v : P
  · simp [eq,v,ZMod.card,m.ne']
  simp [eq,v]

lemma start (E : Event) : model 0 E = if E (fun _ => False) then 1 else 0 := by
  apply const
  intro x
  have eq : probe 0 x = fun _ => False := by
    ext p
    simp [probe,member];omega
  exact iff_of_eq (congrArg E eq)

lemma off (h : roster A = roster B) (E : Event) : model A E = model B E := by
  have eq : period A = period B := by rw [period,h];rfl
  have same (M : ℕ) [NeZero M] : tally M A E = tally M B E := by
    have e (x : ZMod M) : probe A x = probe B x := by funext p;rw [probe,probe,h]
    simp only [tally,e]
  have sub (M : ℕ) [NeZero M] (t : M = period B) : tally M B E = tally (period B) B E := by
    subst M
    rfl
  rw [as_tally,as_tally,same,sub _ eq,eq]

lemma on (g : 2 < B+1 ∧ (B+1).Prime) (E : Event) :
    model (B+1) E =
    (1-1/((B:ℝ)+1)^2)*model B E + 1/((B:ℝ)+1)^2*model B (addHit (B+1) E) := by
  rw [as_tally,tally_step g E _ (increase g),increase g,as_tally,as_tally,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have m : 0 < (period B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  field_simp

theorem recurrence : independent := by
  refine ⟨start,fun B E => ?_⟩
  split
  · rename_i g; exact on g E
  rename_i g
  exact off (skipped g) E

lemma retain_pos (B : ℕ) : 0 < retain B := by
  apply prod_pos
  intro p h
  have pp : (2:ℝ) < p := by exact_mod_cast (member.mp h).1
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))

lemma more (g : 2 < B+1 ∧ (B+1).Prime) :
    retain (B+1) = (1-1/((B:ℝ)+1)^2)*retain B := by
  rw [retain,next g,prod_insert (avoids B),Nat.cast_add,Nat.cast_one]
  rfl

lemma absent (B : ℕ) : model B (alarm B) = 0 := by
  rw [const B (alarm B) False]
  · simp
  intro x
  refine iff_false_intro ?_
  rintro ⟨p,hp,h,_⟩
  exact hp.not_ge (member.mp h).2.1

lemma present (h : A ≤ B) : model B (addHit (B+1) (alarm A)) = 1 := by
  rw [const B _ True]
  · simp
  exact fun _ => iff_true_intro ⟨B+1,by omega,Or.inl rfl⟩

#print axioms recurrence
end
end PrimeLaw
