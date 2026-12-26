import TwinFinite

/-! The Euler product converges to a strictly positive constant.
This argument uses only the elementary telescoping product over integers. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}

open Filter
open scoped Topology

def primes (T : ℕ) := (Icc 2 T).filter Nat.Prime
def density (h : ℕ) : ℝ := ⨅ T : ℕ, product h (primes T)

lemma primes_ok (T : ℕ) : Primes (primes T) := fun _ hp => (mem_filter.mp hp).2

lemma covers (t : X ≤ T) : Covers (primes T) X :=
  fun _ hp d => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,d.trans t⟩,hp⟩

def aux (p : ℕ) := 1 - 1/(p:ℝ)^2

lemma telescoping (n : ℕ) :
    ∏ i ∈ Icc 2 (n+1), aux i = ((n:ℝ)+2)/(2*(n+1)) := by
  induction n with
  | zero => norm_num [Icc_eq_empty_of_lt]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1+1),ih]
    unfold aux
    push_cast
    field_simp
    ring

lemma compare (hp : 2 ≤ p) (h : ℕ) :
    0 ≤ aux p ∧ aux p ≤ 1 ∧ (aux p)^3 ≤ factor h p ∧ factor h p ≤ 1 := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast hp
  have d : 0 ≤ 1/(p:ℝ)^2 := by positivity
  have e : 1/(p:ℝ)^2 ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  let z := 1/(p:ℝ)^2
  have u : (1-z)^3 ≤ 1-2*z := by
    have v : 0 ≤ 1-3*z+z^2 := by unfold z;nlinarith [sq_nonneg z]
    nlinarith [mul_nonneg (show 0 ≤ z from d) v]
  unfold z at u
  unfold aux factor
  have e2 : 2/(p:ℝ)^2 = 2*(1/(p:ℝ)^2) := by ring
  split <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma product_lower (T h : ℕ) : 1/8 ≤ product h (primes T) := by
  have lo : 1/2 ≤ ∏ p ∈ primes T, aux p := by
    have sub : primes T ⊆ Icc 2 (T+1) := by
      intro p hp
      obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨a,by omega⟩
    apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ sub
      (fun p hp => (compare (mem_Icc.mp hp).1 h).1)
      (fun p hp _ => (compare (mem_Icc.mp hp).1 h).2.1))
    rw [telescoping]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have e := pow_le_pow_left₀ (by norm_num) lo 3
  rw [← prod_pow,show (1/2:ℝ)^3 = 1/8 by norm_num] at e
  exact e.trans (prod_le_prod₀ (fun p hp =>
    pow_nonneg (compare (primes_ok T p hp).two_le h).1 3)
    (fun p hp => (compare (primes_ok T p hp).two_le h).2.2.1))

theorem density_lower (h : ℕ) : 1/8 ≤ density h := le_ciInf fun T => product_lower T h

theorem converges (h : ℕ) : Tendsto (fun T => product h (primes T)) atTop (𝓝 (density h)) := by
  apply tendsto_atTop_ciInf _ ⟨1/8,by rintro _ ⟨T,rfl⟩;exact product_lower T h⟩
  intro U V le
  have sub : primes U ⊆ primes V := fun p hp =>
    covers le p (primes_ok U p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
  apply prod_le_prod_of_subset_of_le_one₀ sub
  · intro p hp
    have e := compare (primes_ok V p hp).two_le h
    exact (pow_nonneg e.1 3).trans e.2.2.1
  exact fun p hp _ => (compare (primes_ok V p hp).two_le h).2.2.2

theorem power_error (s : Setup k j R) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*density h| ≤ C*(R:ℝ)^(24*k+29) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(count X h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X:ℝ))).mul (converges h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite_error s (primes_ok T) (covers t) hp hr up

end
end PairBound.Correlation
