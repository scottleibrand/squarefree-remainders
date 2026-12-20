import AtomLocal

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Turn a drop in a threshold event into a covariance. -/

def controls (B p : ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ u, slice B p u → ∃ v, Cells (p^2) (A p) (fun i => f (u i)) v

lemma influence (hp : p ∈ primes B) (cv : controls B p A f)
    (small : 6*ε*size (A p) ≤ z) (ep : 0 < ε) :
    (∑ n ∈ range (modulus B), z/2 * band z ε (f n) *
        (variance A p + prob A p * noise A p n)) ≤
      ∑ n ∈ range (modulus B), above z ε (f n)*noise A p n := by
  apply by_slice hp
  intro u sl
  obtain ⟨v,c⟩ := cv u sl
  have pos := (prime_mem.mp hp).1.1.pos
  have z0 := zero_slice sl c.inside pos
  have ne : 0 ≤ 1-prob A p := sub_nonneg.mpr (prob_bounds c.inside pos).2
  have eq (i) (hi : i ∈ range (p^2)) :
      z/2 * band z ε (f (u i)) * (variance A p + prob A p * noise A p (u i)) =
        z/2 * band z ε v * (variance A p + prob A p * noise A p (u i)) := by
    by_cases h : i ∈ A p
    · rw [noise,sl.1 i hi,yes h,variance]
      ring
    rw [show f (u i) = v from c.zero i hi h]
  have eq' (i) (hi : i ∈ range (p^2)) :
      above z ε (f (u i))*noise A p (u i) = above z ε v*noise A p (u i) +
        (1-prob A p)*(above z ε v-above z ε (f (u i))) := by
    by_cases h : i ∈ A p
    · rw [noise,sl.1 i hi,yes h]
      ring
    rw [show f (u i) = v from c.zero i hi h,sub_self,mul_zero,add_zero]
  rw [sum_congr rfl eq,sum_congr rfl eq',← mul_sum,sum_add_distrib,
    ← mul_sum,z0,mul_zero,add_zero,sum_const,card_range,nsmul_eq_mul,
    sum_add_distrib,← mul_sum,z0,mul_zero,zero_add,← mul_sum]
  have iden : ((p^2:ℕ):ℝ)*variance A p = size (A p)*(1-prob A p) := by
    rw [Nat.cast_pow,variance,← mul_assoc]
    congr 1
    rw [prob,mul_div_cancel₀ _ (by positivity)]
  rw [iden]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (drop_full c small ep) ne)

end
end LocalLaw
