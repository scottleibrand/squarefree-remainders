import RepresentationBias
import AtomQuestion

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Average first in the residue at one prime square. All functions
below can also depend on every other residue. -/

def slice (B p : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ i ∈ range (p^2), (u i) % (p^2) = i) ∧
  ∀ q ∈ primes B, q ≠ p → ∀ i : ℕ, u i ≡ u 0 [MOD q^2]

theorem crt_range (hp : 0 < p) (hq : 0 < q) (co : p.Coprime q) (f : ℕ → ℝ) :
    ∑ n ∈ range (p*q), f n =
      ∑ b ∈ range q, ∑ a ∈ range p, f (Nat.chineseRemainder co a b).val := by
  trans ∑ x ∈ (range q) ×ˢ (range p), f (Nat.chineseRemainder co x.2 x.1).val
  swap
  · rw [sum_product]
  refine sum_bij' (fun n _ => (n%q,n%p))
    (fun x _ => (Nat.chineseRemainder co x.2 x.1).val) ?_ ?_ ?_ ?_ ?_
  · exact fun n _ => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hq),mem_range.mpr (Nat.mod_lt n hp)⟩
  · exact fun x _ => mem_range.mpr (Nat.chineseRemainder_lt_mul co _ _ hp.ne' hq.ne')
  · intro n hn
    have c := (Nat.chineseRemainder co (n%p) (n%q)).property
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨c.1.trans (Nat.mod_modEq ..),c.2.trans (Nat.mod_modEq ..)⟩).eq_of_lt_of_lt
        (Nat.chineseRemainder_lt_mul co _ _ hp.ne' hq.ne') (mem_range.mp hn)
  · rintro ⟨b,a⟩ hx
    obtain ⟨l,r⟩ := mem_product.mp hx
    have c := (Nat.chineseRemainder co a b).property
    exact Prod.ext (Eq.trans c.2 (Nat.mod_eq_of_lt (mem_range.mp l)))
      (Eq.trans c.1 (Nat.mod_eq_of_lt (mem_range.mp r)))
  · intro n hn
    have c := (Nat.chineseRemainder co (n%p) (n%q)).property
    exact congrArg f (((Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨c.1.trans (Nat.mod_modEq ..),c.2.trans (Nat.mod_modEq ..)⟩).eq_of_lt_of_lt
        (Nat.chineseRemainder_lt_mul co _ _ hp.ne' hq.ne') (mem_range.mp hn)).symm

lemma by_slice (hp : p ∈ primes B) (f g : ℕ → ℝ)
    (h : ∀ u, slice B p u → ∑ i ∈ range (p^2), f (u i) ≤ ∑ i ∈ range (p^2), g (u i)) :
    ∑ n ∈ range (modulus B), f n ≤ ∑ n ∈ range (modulus B), g n := by
  let L := ∏ q ∈ (primes B).erase p, q^2
  have pp := (prime_mem.mp hp).1.1
  have lp : 0 < L := prod_pos fun _ hq =>
    pow_pos (prime_mem.mp (mem_erase.mp hq).2).1.1.pos _
  have co : (p^2).Coprime L := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,m⟩ := mem_erase.mp hq
    exact ((Nat.coprime_primes pp (prime_mem.mp m).1.1).mpr ne.symm).pow_right _
  have eq : modulus B = p^2*L := (mul_prod_erase (primes B) (fun q : ℕ => q^2) hp).symm
  have ap := pow_pos pp.pos 2
  rw [eq,crt_range ap lp co,crt_range ap lp co g]
  apply sum_le_sum
  intro b _
  apply h (fun i => (Nat.chineseRemainder co i b).val)
  constructor
  · exact fun i hi => Eq.trans (Nat.chineseRemainder co i b).property.1
      (Nat.mod_eq_of_lt (mem_range.mp hi))
  intro q hq ne i
  have d : q^2 ∣ L := dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hq⟩)
  exact Nat.ModEq.of_dvd d ((Nat.chineseRemainder co i b).property.2.trans
    (Nat.chineseRemainder co 0 b).property.2.symm)

end
end LocalLaw
