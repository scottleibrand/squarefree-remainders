import SpreadInvariant

/-! A large atom of the fourth convolution forces a dense sum graph. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] {f g : G → ℝ}
  {K N M u x y z : ℝ}

lemma discard (mp : 0 < M) (up : 0 < u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (a : x ≤ M) (b : y ≤ M) (c : z ≤ M) :
    x*y*z ≤ u*(y*z+x*z+x*y) + M^3*flag (u ≤ x ∧ u ≤ y ∧ u ≤ z) := by
  have nn : 0 ≤ M^3*flag (u ≤ x ∧ u ≤ y ∧ u ≤ z) :=
    mul_nonneg (by positivity) (nn _)
  by_cases h : u ≤ x ∧ u ≤ y ∧ u ≤ z
  · rw [yes h,mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul a b hy mp.le) c hz (by positivity)
  push Not at h
  by_cases l : u ≤ x
  · by_cases r : u ≤ y
    · have bd := mul_le_mul_of_nonneg_left (h l r).le (mul_nonneg hx hy)
      linarith only [bd,nn,mul_nonneg up.le (mul_nonneg hy hz),mul_nonneg up.le (mul_nonneg hx hz)]
    have bd := mul_le_mul_of_nonneg_left (le_of_not_ge r) (mul_nonneg hx hz)
    linarith only [bd,nn,mul_nonneg up.le (mul_nonneg hy hz),mul_nonneg up.le (mul_nonneg hx hy)]
  have bd := mul_le_mul_of_nonneg_left (le_of_not_ge l) (mul_nonneg hy hz)
  linarith only [bd,nn,mul_nonneg up.le (mul_nonneg hx hz),mul_nonneg up.le (mul_nonneg hx hy)]

lemma edge_count (A D : Finset G) :
    ∑ x, ∑ y, flag (x ∈ A ∧ y ∈ A ∧ x+y ∈ D) = Graph.edges A D := by
  have eq (x : G) : ∑ y, flag (x ∈ A ∧ y ∈ A ∧ x+y ∈ D) =
      if x ∈ A then size (Graph.near A D x) else 0 := by
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx,flag_sum]
      apply congrArg size
      ext
      simp [hx,Graph.near]
    simp [hx,flag]
  simp_rw [eq]
  rw [← sum_filter]
  simp [Graph.edges]

lemma cross (hf : Prob f) (hg : Prob g) :
    ∑ x, ∑ y, (f y*g (x+y)+f x*g (x+y)+f x*f y) = 3 := by
  have l (x : G) : ∑ y, g (x+y) = 1 := Equiv.sum_comp (Equiv.addLeft x) g |>.trans hg.mass
  have r (y : G) : ∑ x, g (x+y) = 1 := Equiv.sum_comp (Equiv.addRight y) g |>.trans hg.mass
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun x y => f y*g (x+y))]
  simp_rw [← mul_sum,r,l,hf.mass,mul_one]
  rw [hf.mass]
  norm_num

lemma truncation (hf : Prob f) (hg : Prob g) (mp : 0 < M) (up : 0 < u)
    (bf : ∀ x, f x ≤ M) (bg : ∀ z, g z ≤ M) :
    ∑ x, ∑ y, f x*f y*g (x+y) ≤
      3*u + M^3*Graph.edges (heavy f u) (heavy g u) := by
  rw [mul_comm (3:ℝ),← cross hf hg,← edge_count]
  simp_rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  simp only [heavy_mem]
  exact discard mp up (hf.pos _) (hf.pos _) (hg.pos _) (bf x) (bf y) (bg _)

def reflect (f : G → ℝ) (z x : G) := mix f f (z-x)

lemma reflect_prob (hf : Prob f) (z : G) : Prob (reflect f z) :=
  ⟨fun _ => (hf.mix hf).pos _,((Equiv.subLeft z).sum_comp (mix f f)).trans (hf.mix hf).mass⟩

lemma dense (hf : Prob f) (kp : 0 < K) (np : 0 < N)
    (bf : ∀ x, f x ≤ 1/N) {z : G} (large : 4/(K*N) ≤ quad f z) :
    N^2/K ≤ Graph.edges (heavy f (1/(K*N))) (heavy (reflect f z) (1/(K*N))) := by
  have t := truncation hf (reflect_prob hf z) (by positivity : 0 < 1/N)
    (by positivity : 0 < 1/(K*N)) bf (fun _ => mix_bound hf bf _)
  rw [quad,mix_pair] at large
  have le := large.trans t
  field_simp at le ⊢
  linarith only [le]

end
end Spread
