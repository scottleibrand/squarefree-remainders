import AtomCRT

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Indicators of active primes are pairwise independent, even
though the sets of exponents they remove can overlap arbitrarily. -/

def prob (A : ℕ → Finset ℕ) (p : ℕ) : ℝ := size (A p)/(p:ℝ)^2
def noise (A : ℕ → Finset ℕ) (p n : ℕ) := prob A p - flag (n % p^2 ∈ A p)
def variance (A : ℕ → Finset ℕ) (p : ℕ) := prob A p * (1 - prob A p)
def energy (A : ℕ → Finset ℕ) (J : Finset ℕ) := ∑ p ∈ J, variance A p

lemma prob_bounds (sub : A p ⊆ range (p^2)) (pos : 0 < p) :
    0 ≤ prob A p ∧ prob A p ≤ 1 := by
  have h := size_mono sub
  rw [size, size,card_range,Nat.cast_pow] at h
  exact ⟨div_nonneg (size_nonneg _) (by positivity),(div_le_one (by positivity)).mpr h⟩

lemma variance_nonneg (sub : A p ⊆ range (p^2)) (pos : 0 < p) : 0 ≤ variance A p := by
  have b := prob_bounds sub pos
  exact mul_nonneg b.1 (sub_nonneg.mpr b.2)

lemma sum_indicator (sub : S ⊆ range N) : ∑ i ∈ range N, flag (i ∈ S) = size S := by
  rw [flag_sum,show (range N).filter (fun i => i ∈ S) = S by
    ext i
    simp
    exact fun h => mem_range.mp (sub h)]

lemma zero_slice {u : ℕ → ℕ} (sl : slice B p u) (sub : A p ⊆ range (p^2))
    (pos : 0 < p) : ∑ i ∈ range (p^2), noise A p (u i) = 0 := by
  unfold noise
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
  rw [sum_congr rfl (g:=fun i => flag (i ∈ A p)) (fun i hi => by rw [sl.1 i hi]),
    sum_indicator sub,prob]
  field_simp
  ring

lemma orthogonal (hp : p ∈ primes B) (hq : q ∈ primes B) (ne : q ≠ p)
    (sub : A p ⊆ range (p^2)) :
    ∑ n ∈ range (modulus B), noise A p n * noise A q n = 0 := by
  have hh (u : ℕ → ℕ) (hu : slice B p u) :
      ∑ i ∈ range (p^2), noise A p (u i) * noise A q (u i) = 0 := by
    have eq (i : ℕ) : noise A q (u i) = noise A q (u 0) := by
      unfold noise
      rw [show u i % q^2 = u 0 % q^2 from hu.2 q hq ne i]
    rw [sum_congr rfl (g:=fun i => noise A p (u i)*noise A q (u 0)) (fun i _ => by rw [eq i])]
    rw [← sum_mul,zero_slice hu sub (prime_mem.mp hp).1.1.pos,zero_mul]
  rw [← sum_const_zero (s:=range (modulus B))]
  apply le_antisymm
  · exact by_slice hp _ _ fun u hu => by simpa using (hh u hu).le
  exact by_slice hp _ _ fun u hu => by simpa using (hh u hu).ge

lemma diagonal (hp : p ∈ primes B) (sub : A p ⊆ range (p^2)) :
    ∑ n ∈ range (modulus B), noise A p n * noise A p n =
      (modulus B:ℝ)*variance A p := by
  have hh (u : ℕ → ℕ) (hu : slice B p u) :
      ∑ i ∈ range (p^2), noise A p (u i) * noise A p (u i) =
        ∑ _ ∈ range (p^2), variance A p := by
    have eq (i : ℕ) : noise A p (u i) * noise A p (u i) =
        variance A p + (2*prob A p-1)*noise A p (u i) := by
      unfold variance noise flag
      split <;> ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,zero_slice hu sub (prime_mem.mp hp).1.1.pos,mul_zero,add_zero]
  rw [show (modulus B:ℝ)*variance A p = ∑ _ ∈ range (modulus B), variance A p by
    rw [sum_const,card_range,nsmul_eq_mul]]
  exact le_antisymm (by_slice hp _ _ fun u hu => (hh u hu).le)
    (by_slice hp _ _ fun u hu => (hh u hu).ge)

end
end LocalLaw
