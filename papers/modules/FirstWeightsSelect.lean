import FirstWeightsSum

/-! An unblocked exponent at a fixed cutoff can be selected
before any omitted prime is examined. Each selected power is legal
once the binary height is greater than t. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}

open ZeroStatement (miss)

def test (B t : ℕ) (x : ℕ) := flag (blocked B t x)

lemma low (B t n : ℕ) : test B t n ≤ waiting t n := by
  by_cases h : blocked B t n
  · have bad : ∀ i : ℕ, 0 < i → i ≤ t → 2^i < n → ¬ Squarefree (n-2^i) := by
      intro i ip le lt sf
      obtain ⟨p,pr,_,_,eq⟩ := h _ ip le
      apply Nat.squarefree_iff_prime_squarefree.mp sf p pr
      rw [← sq]
      exact (Nat.modEq_iff_dvd' lt.le).mp eq
    rw [test,yes h]
    exact (yes bad).symm.le
  rw [test,no h]
  exact nn _

lemma select (B t : ℕ) :
    ∃ f : ℕ → ℕ, ∀ n, 2^t < n → Odd n →
      waiting t n ≤ test B t n + flag (miss B f n) := by
  have w (x : ℕ) : ∃ i : ℕ, ¬blocked B t x → 0 < i ∧ i ≤ t ∧ ¬hit B i x := by
    by_cases y : blocked B t x
    · exact ⟨0,fun h => (h y).elim⟩
    have u : ∃ i, 0 < i ∧ i ≤ t ∧ ¬hit B i x := by
      by_contra! ne
      exact y ne
    exact ⟨u.choose,fun _ => u.choose_spec⟩
  choose g spec using w
  let f x := (2:ℕ)^(g x)
  refine ⟨f,fun n lt odd => ?_⟩
  by_cases b : blocked B t n
  · rw [test,yes b]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (nn _))
  by_cases y : ∀ i : ℕ, 0 < i → i ≤ t → 2^i < n → ¬ Squarefree (n-2^i)
  · let i := g (n%modulus B)
    obtain ⟨ip,le,nh⟩ := spec _ (mt (blocked_eq t (Nat.mod_modEq n (modulus B))).mp b)
    have l : 2^i < n := (Nat.pow_le_pow_right (by decide) le).trans_lt lt
    have bad := y i ip le l
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p,pr,dv⟩ := bad
    have o : 2 < p := by
      by_contra! z
      have d := (dvd_mul_right p p).trans dv
      rw [le_antisymm z pr.two_le] at d
      have even : Even ((2:ℕ)^i) := even_iff_two_dvd.mpr (dvd_pow_self _ ip.ne')
      have := Nat.odd_iff.mp (Nat.Odd.sub_even l.le odd even)
      omega
    rw [← sq] at dv
    have gt : B < p := lt_of_not_ge (fun x => nh
      ((hit_eq _ (Nat.mod_modEq n (modulus B))).mpr
        ⟨p,pr,o,x,(Nat.modEq_iff_dvd' l.le).mpr dv⟩))
    have m : miss B f n := by
      rw [miss,NoHit.same]
      exact ⟨l,p,gt,pr,dv⟩
    rw [yes m]
    exact (flag_le_one _).trans (le_add_of_nonneg_left (nn _))
  change flag _ ≤ _
  rw [no y]
  exact add_nonneg (nn _) (nn _)

#print axioms low
#print axioms select

end
end FirstWeights
