import SpreadPlateau

/-! A fourth convolution either reduces point masses or the distribution
was already spread over many residues. -/
namespace Spread
open Finset Real
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Finset (Sq p)} {f : Sq p → ℝ}
  {N K M t u r : ℝ}

structure Regular (H : Finset (Sq p)) (f : Sq p → ℝ) : Prop where
  hp : 1 ≤ size H
  pt : size H ≤ p
  unit : ∀ a ∈ H, IsUnit a
  inj : Set.InjOn (red p) H
  prob : Prob f
  symm : invariant H f
  cap : ∀ z, fibre f z ≤ 1/size H

lemma Regular.walk (h : Regular H f) {m : ℕ} (mp : 0 < m) : Regular H (walk f m) :=
  ⟨h.hp,h.pt,h.unit,h.inj,h.prob.walk m,h.symm.walk h.unit mp,fibre_walk h.prob h.cap mp⟩

theorem plateau (h : Regular H f) (kp : 2 ≤ K) (tn : size H ≤ N)
    (bf : ∀ x, f x ≤ 1/N) {z : Sq p} (large : 4/(K*N) ≤ quad f z) :
    size H ≤ K^loss ∨ size H^3 ≤ K^loss*N ∨ (p:ℝ)^2 ≤ K^loss*N := by
  have k : 0 < K := by linarith
  have n : 0 < N := by linarith [h.hp]
  exact expand kp h.hp h.pt tn h.unit h.inj (h.symm.heavy (u:=1/(K*N)))
    (heavy_fibre k n h.prob h.cap) (heavy_size k n h.prob) (heavy_size k n (reflect_prob h.prob z))
    (dense h.prob k n bf large)

def ceiling (t u : ℝ) := Real.sqrt t / t^3 + Real.sqrt u / u^2

lemma ceiling_nn (ht : 0 ≤ t) (u : ℝ) : 0 ≤ ceiling t u := by
  unfold ceiling;positivity

lemma small_peak (ht : 1 < t) (hu : t ≤ u) (pos : 0 < N)
    (le : K^loss ≤ Real.sqrt t)
    (h : t ≤ K^loss ∨ t^3 ≤ K^loss*N ∨ u^2 ≤ K^loss*N) :
    1/N ≤ ceiling t u := by
  have tp : 0 < t := by linarith
  have up : 0 < u := by linarith
  unfold ceiling
  rcases h with a|a|a
  · have e := a.trans le
    nlinarith [Real.sq_sqrt tp.le]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_le_div_iff₀ pos (by positivity),one_mul]
    exact a.trans (mul_le_mul_of_nonneg_right le pos.le)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_le_div_iff₀ pos (by positivity),one_mul]
  exact a.trans (mul_le_mul_of_nonneg_right (le.trans (Real.sqrt_le_sqrt hu)) pos.le)

lemma step (h : Regular H f) (gt : 1 < size H) (rp : 4 ≤ r)
    (budget : (r^2)^loss ≤ Real.sqrt (size H)) (x : Sq p) :
    (∀ y, f y ≤ ceiling (size H) p) ∨ (∃ y, quad f x ≤ f y/r) := by
  obtain ⟨m,mp,bd,y,hy⟩ := h.prob.maximum
  have pos : 0 < r := by linarith
  have tp : 0 < size H := by linarith
  have tn : size H ≤ 1/m := by
    have u := fibre_cap h.prob h.cap y
    rw [hy,le_div_iff₀ tp] at u
    rw [le_div_iff₀ mp,mul_comm]
    exact u
  by_cases large : 4/(r^2*(1/m)) ≤ quad f x
  · have a := plateau h (by nlinarith : 2 ≤ r^2) tn (by simpa using bd) large
    have b := small_peak gt h.pt (by positivity : 0 < 1/m) budget a
    rw [one_div,one_div,inv_inv] at b
    exact .inl (fun z => (bd z).trans b)
  right
  refine ⟨y,(le_of_not_ge large).trans ?_⟩
  rw [hy]
  field_simp
  linarith

end
end Spread
