import PrimeLawBasic

/-! Add one independent coordinate using the Chinese remainder theorem.
All events are allowed, including functions inspecting the entire set. -/
namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement DigitLocal
open scoped Classical
noncomputable section
variable {B M : ℕ}

lemma coprime (g : (B+1).Prime) : ((B+1)^2).Coprime (period B) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro q hq
  have h := member.mp hq
  exact ((Nat.coprime_primes g h.2.2).mpr (by omega)).pow_right _

lemma increase (g : 2 < B+1 ∧ (B+1).Prime) :
    period (B+1) = (B+1)^2*period B := by
  rw [period,next g,prod_insert (avoids B)];rfl

lemma sum_one (M : ℕ) [NeZero M] (a b : ℝ) :
    (∑ u : ZMod M, if u = 0 then a else b) = ((M:ℝ)-1)*b + a := by
  have e (u : ZMod M) : (if u = 0 then a else b) = b+(if u=0 then a-b else 0) := by
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq']
  simp only [mem_univ,ite_true]
  ring

lemma project (g : 2 < B+1 ∧ (B+1).Prime) (E : Event) (a : ℕ) :
    E (probe (B+1) (a:ZMod ((B+1)^2*period B))) =
      if (a:ZMod ((B+1)^2)) = 0 then addHit (B+1) E (probe B (a:ZMod (period B)))
      else E (probe B (a:ZMod (period B))) := by
  have cv : ∀ p ∈ roster (B+1), p^2 ∣ (B+1)^2*period B := by
    rw [← increase g]
    exact fun _ => divides
  simp only [ZMod.natCast_eq_zero_iff]
  split
  · rename_i d
    apply congrArg E
    funext q
    apply propext
    rw [cast_probe cv,next g,mem_insert,cast_probe (fun _ => divides)]
    constructor
    · rintro ⟨e|h,t⟩
      · exact Or.inl e
      exact Or.inr ⟨h,t⟩
    rintro (rfl|⟨h,t⟩)
    · exact ⟨Or.inl rfl,d⟩
    exact ⟨Or.inr h,t⟩
  rename_i nd
  apply congrArg E
  funext q
  apply propext
  rw [cast_probe cv,next g,mem_insert,cast_probe (fun _ => divides)]
  constructor
  · rintro ⟨e|h,t⟩
    · exact False.elim (nd (e ▸ t))
    exact ⟨h,t⟩
  exact fun ⟨h,t⟩ => ⟨Or.inr h,t⟩

lemma tally_step (g : 2 < B+1 ∧ (B+1).Prime) (E : Event)
    (M : ℕ) [NeZero M] (eq : M = (B+1)^2*period B) :
    tally M (B+1) E =
      (((B:ℝ)+1)^2-1)*tally (period B) B E + tally (period B) B (addHit (B+1) E) := by
  subst M
  let e := ZMod.chineseRemainder (coprime g.2)
  let f := fun u : ZMod ((B+1)^2) × ZMod (period B) =>
    if u.1 = 0 then flag (addHit (B+1) E (probe B u.2)) else flag (E (probe B u.2))
  have proj (x : ZMod ((B+1)^2*period B)) : flag (E (probe (B+1) x)) = f (e x) := by
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a:ZMod ((B+1)^2*period B)) = x :=
      ⟨x.val,ZMod.natCast_zmod_val x⟩
    rw [map_natCast,project g E a]
    simp only [f,Prod.fst_natCast,Prod.snd_natCast,apply_ite flag]
  unfold tally
  simp_rw [proj]
  rw [show ∑ x, f (e x) = ∑ u, f u from e.toEquiv.sum_comp f,Fintype.sum_prod_type_right]
  simp only [f,sum_one,Nat.cast_pow,Nat.cast_add,Nat.cast_one,sum_add_distrib,← mul_sum]

#print axioms tally_step
end
end PrimeLaw
