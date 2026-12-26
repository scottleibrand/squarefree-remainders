import SpreadPairs

/-! With a large supply of small slopes, B must be small, very large,
or concentrated in a small number of fibres of reduction. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B S : Finset (Sq p)} {D F w : ℝ}

lemma energy_upper (h : Set.InjOn (red p) S ∧ w = 0 ∨ w = (p:ℝ))
    (bd : ∀ z, size (B.filter (fun y => red p y = z)) ≤ F) :
    ∑ a ∈ S, pairs (B ×ˢ B) (line a) ≤
      size B^2 * (size S + size B^2 + w*F^2) := by
  have wp : 0 ≤ w := by rcases h with ⟨_,rfl⟩|rfl <;> simp
  rw [average_swap]
  conv_rhs => lhs; rw [sq,← size_prod]
  rw [← sum_scale]
  apply sum_le_sum
  intro u hu
  apply (sum_le_sum (fun v _ => collision h u v)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_eq_flag hu,
    sum_size,mul_one,size_prod,← sq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (fibre_product bd u) wp) _

lemma energy_lower {R : Type*} [CommRing R] {B S : Finset R} (h : ∀ a ∈ S, small B D a) :
    size S * (size B^2)^2 ≤ D * size B * ∑ a ∈ S, pairs (B ×ˢ B) (fun u => a*u.2 - u.1) := by
  rw [← sum_scale,mul_sum]
  apply sum_le_sum
  intro a ha
  have sub : ∀ u ∈ B ×ˢ B, a*u.2 - u.1 ∈ scale a B - B := fun u hu =>
    mem_sub.mpr ⟨_,scale_mem (mem_product.mp hu).2 a,_,(mem_product.mp hu).1,rfl⟩
  have le := cauchy (f:=fun u : R × R => a*u.2-u.1) sub
  rw [size_prod,← sq] at le
  exact le.trans (mul_le_mul_of_nonneg_right (h _ ha) (pairs_nn ..))

lemma energy (ne : B.Nonempty) (dp : 0 ≤ D) (h : Set.InjOn (red p) S ∧ w = 0 ∨ w = (p:ℝ))
    (bd : ∀ z, size (B.filter (fun y => red p y = z)) ≤ F)
    (cheap : ∀ a ∈ S, small B D a) :
    size S * size B ≤ D*(size S + size B^2 + w*F^2) := by
  have pos := size_pos.mpr ne
  have le := (energy_lower cheap).trans
    (mul_le_mul_of_nonneg_left (energy_upper h bd) (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < size B^3)
  linarith only [le]

lemma energy_cases (ne : B.Nonempty) (dp : 0 ≤ D)
    (h : Set.InjOn (red p) S ∧ w = 0 ∨ w = (p:ℝ))
    (bd : ∀ z, size (B.filter (fun y => red p y = z)) ≤ F)
    (cheap : ∀ a ∈ S, small B D a) (sp : 0 < size S) :
    size B ≤ 3*D ∨ size S ≤ 3*D*size B ∨ size S*size B ≤ 3*D*w*F^2 := by
  have le := energy ne dp h bd cheap
  by_contra! t
  have a := mul_lt_mul_of_pos_left t.1 sp
  have b := mul_lt_mul_of_pos_right t.2.1 (size_pos.mpr ne)
  linarith only [a,b,t.2.2,le]

theorem spread (s : Seed B D)
    (bd : ∀ z, size (B.filter (fun y => red p y = z)) ≤ F) :
    size B ≤ 3*cost D 11 ∨ size (pool B D 0)^4 ≤ 3*cost D 11*size B ∨
      (p:ℝ)^2 ≤ 3*cost D 11*size B ∨ (p:ℝ)*size B ≤ 3*cost D 11*F^2 := by
  have dp := (show (0:ℝ) ≤ 1 by norm_num).trans (cost_ge s.dp 11)
  have bp := size_pos.mpr s.ne
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have reach := amplify s
  generalize cost D 11 = E at dp reach ⊢
  rcases reach with full|⟨S,le,inj,cheap⟩
  · have eq : size (univ : Finset (Sq p)) = (p:ℝ)^2 := by
      unfold size Sq
      rw [card_univ,ZMod.card,Nat.cast_pow]
    have c := energy_cases s.ne dp (S:=univ) (.inr rfl) bd (fun a _ => full a)
      (by rw [eq];positivity)
    rw [eq] at c
    rcases c with a|b|e
    · exact .inl a
    · exact .inr (.inr (.inl b))
    · exact .inr (.inr (.inr (le_of_mul_le_mul_left (by linarith only [e]) pp)))
  by_cases sp : 0 < size S
  · rcases energy_cases s.ne dp (.inl ⟨inj,rfl⟩) bd cheap sp with a|b|e
    · exact .inl a
    · exact .inr (.inl (le.trans b))
    · rw [mul_zero,zero_mul] at e
      exact ((mul_pos sp bp).not_ge e).elim
  exact .inr (.inl (le.trans ((le_of_not_gt sp).trans (by positivity))))

end
end Spread
