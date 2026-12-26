import SpreadCount

/-! Average the number of collisions of a y − x. Distinct slopes
modulo p give the field count. Repeated slopes can only add collisions
inside a fibre of reduction on both coordinates. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B S : Finset (Sq p)}
  {D F w : ℝ} {u v : Sq p × Sq p}

def line (a : Sq p) (u : Sq p × Sq p) := a*u.2 - u.1

lemma digits {a b : Sq p} (r : red p a = red p b) (d : a.val/p = b.val/p) : a = b := by
  have mod (x : Sq p) : (red p x).val = x.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast]
  have e : a.val = b.val := calc
    _ = (red p a).val + p*(a.val/p) := by rw [mod,Nat.mod_add_div]
    _ = (red p b).val + p*(b.val/p) := by rw [r,d]
    _ = _ := by rw [mod,Nat.mod_add_div]
  exact ZMod.val_injective _ e

lemma same_size (h : ∀ a ∈ S, ∀ b ∈ S, red p a = red p b) : size S ≤ p := by
  have pr : p.Prime := Fact.out
  have sub : ∀ a ∈ S, a.val/p ∈ range p := fun a _ => mem_range.mpr
    ((Nat.div_lt_iff_lt_mul pr.pos).mpr ((ZMod.val_lt a).trans_eq (pow_two p)))
  have c := card_le_card_of_injOn (fun a : Sq p => a.val/p) sub
    (fun a ha b hb => digits (h a ha b hb))
  rw [card_range] at c
  exact Nat.cast_le.mpr c

omit [Fact p.Prime] in
lemma line_eq {a : Sq p} (h : line a u = line a v) :
    a*(u.2-v.2) = u.1-v.1 := by
  unfold line at h
  rw [mul_sub,sub_eq_sub_iff_sub_eq_sub]
  exact h

lemma pair_red (ne : u ≠ v) {a b : Sq p}
    (ha : line a u = line a v) (hb : line b u = line b v) : red p a = red p b := by
  have n : u.2-v.2 ≠ 0 := by
    intro e
    have eq := line_eq ha
    rw [e,mul_zero] at eq
    exact ne (Prod.ext (sub_eq_zero.mp eq.symm) (sub_eq_zero.mp e))
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact mul_cancel n (by rw [mul_comm,sub_mul,line_eq ha,line_eq hb,sub_self])

lemma pair_unit {a b : Sq p} (ne : a ≠ b)
    (ha : line a u = line a v) (hb : line b u = line b v) :
    red p v.1 = red p u.1 ∧ red p v.2 = red p u.2 := by
  have e := mul_cancel (sub_ne_zero.mpr ne) (show (a-b)*(u.2-v.2) = 0 by
    rw [sub_mul,line_eq ha,line_eq hb,sub_self])
  have e' := congrArg (red p) (line_eq ha)
  rw [map_mul,e,mul_zero,map_sub] at e'
  rw [map_sub] at e
  exact ⟨(sub_eq_zero.mp e'.symm).symm,(sub_eq_zero.mp e).symm⟩

lemma collision (cost : Set.InjOn (red p) S ∧ w = 0 ∨ w = (p:ℝ)) (u v : Sq p × Sq p) :
    ∑ a ∈ S, flag (line a u = line a v) ≤
      size S * flag (u = v) + 1 + w * flag (red p v.1 = red p u.1 ∧ red p v.2 = red p u.2) := by
  have wp : 0 ≤ w := by rcases cost with ⟨_,rfl⟩|rfl <;> simp
  by_cases ne : u = v
  · subst u
    simp [flag,size]
    linarith
  rw [flag_sum,no ne,mul_zero,zero_add]
  let T := S.filter (fun a => line a u = line a v)
  have eq : ∀ a ∈ T, ∀ b ∈ T, red p a = red p b :=
    fun _ ha _ hb => pair_red ne (mem_filter.mp ha).2 (mem_filter.mp hb).2
  by_cases low : T.card ≤ 1
  · exact (show size T ≤ 1 by unfold size;exact_mod_cast low).trans
      (le_add_of_nonneg_right (mul_nonneg wp (nn _)))
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (lt_of_not_ge low)
  have ex := pair_unit hne (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [yes ex,mul_one]
  rcases cost with ⟨inj,_⟩|rfl
  · exact (hne (inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (eq _ ha _ hb))).elim
  exact (same_size eq).trans (le_add_of_nonneg_left (by norm_num))

end
end Spread
