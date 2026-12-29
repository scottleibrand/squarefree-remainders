import Bits
import Transfer
open Filter Topology MeasureTheory
noncomputable section
namespace DeltaLimit

/-- For each fixed length, the corresponding largest prime occurrences
eventually split off one by one and have the stated scaled log limits. -/
structure Aligned (N : ℕ → ℕ) (l p : ℕ → ℝ) where
  q : ℕ → ℕ → ℕ
  rem : ℕ → ℕ → ℕ
  start : ∀ i, rem i 0 = N i
  step : ∀ j, ∀ᶠ i in atTop, rem i j = q i j * rem i (j+1) ∧
    (q i j).Prime ∧ (q i j).Coprime (rem i (j+1))
  size : ∀ i, N i ≠ 0 ∧ Real.log (N i) * l i ≤ 1
  scale : ∀ i, 0 ≤ l i
  conv : ∀ j, Tendsto (fun i => Real.log (q i j) * l i) atTop (𝓝 (p j))
  full : HasSum p 1

namespace Aligned
variable {N : ℕ → ℕ} {l p : ℕ → ℝ} (A : Aligned N l p)

def logs (i j : ℕ) := Real.log (A.q i j) * l i
def part (u : ℝ) (J i : ℕ) := ∏ j ∈ Finset.range J, bit u (A.logs i j)

lemma block (u : ℝ) (J : ℕ) : ∀ᶠ i in atTop, A.rem i J ≠ 0 ∧
    (∑ j ∈ Finset.range J, A.logs i j) + Real.log (A.rem i J)*l i ≤ 1 ∧
    phi (N i) (l i) u = A.part u J i * phi (A.rem i J) (l i) u := by
  induction J with
  | zero =>
    filter_upwards with i
    simpa [A.start,part] using A.size i
  | succ J ih =>
    filter_upwards [ih,A.step J] with i hi hs
    obtain ⟨eq,hp,hc⟩ := hs
    have hn : A.rem i (J+1) ≠ 0 := by
      intro h
      exact hi.1 (by rw [eq,h,mul_zero])
    refine ⟨hn,?_,?_⟩
    · have h := hi.2.1
      have := hp.pos
      rw [eq,Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h
      rw [Finset.sum_range_succ]
      unfold logs at *
      linarith
    · rw [hi.2.2, eq, strip_prime hp hn hc]
      unfold part logs
      rw [Finset.prod_range_succ]
      ring

lemma approx (u : ℝ) (J : ℕ) : ∀ᶠ i in atTop,
    dist (phi (N i) (l i) u) (A.part u J i) ≤
      |2*Real.pi*u| * (1 - ∑ j ∈ Finset.range J, A.logs i j) := by
  filter_upwards [A.block u J] with i hi
  rw [dist_eq_norm, hi.2.2, ← mul_sub_one, norm_mul]
  have hp : ‖A.part u J i‖ ≤ 1 := by
    unfold part
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => bit_norm _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
    ((rest hi.1 (A.scale i) u).trans (mul_le_mul_of_nonneg_left
      (by linarith [hi.2.1]) (abs_nonneg _)))

include A in
theorem point (u : ℝ) :
    Tendsto (fun i => phi (N i) (l i) u) atTop (𝓝 (bits p u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have tail := ((A.full.tendsto_sum_nat.const_sub 1).const_mul |2*Real.pi*u|)
  rw [sub_self,mul_zero] at tail
  obtain ⟨J,ht,hp⟩ := ((tail.eventually_lt_const he).and
    (Metric.tendsto_nhds.mp (bits_limit A.full u) _ he)).exists
  have h1 : Tendsto (fun i => |2*Real.pi*u| * (1-∑ j ∈ Finset.range J, A.logs i j))
      atTop (𝓝 (|2*Real.pi*u| * (1-∑ j ∈ Finset.range J, p j))) :=
    ((tendsto_finsetSum _ (fun j _ => A.conv j)).const_sub 1).const_mul _
  have h2 : Tendsto (A.part u J) atTop (𝓝 (∏ j ∈ Finset.range J, bit u (p j))) := by
    have hc : Continuous (bit u) := by unfold bit phase wave; fun_prop
    exact tendsto_finsetProd (f := fun j i => bit u (A.logs i j)) _
      (fun j _ => (hc.tendsto _).comp (A.conv j))
  filter_upwards [A.approx u J, h1.eventually_lt_const ht, Metric.tendsto_nhds.mp h2 _ he]
    with i hx hy hz
  have hxy := hx.trans_lt hy
  exact (dist_triangle _ (A.part u J i) _).trans_lt (by
    have hprod := dist_triangle (A.part u J i) (∏ j ∈ Finset.range J, bit u (p j)) (bits p u)
    linarith)
end Aligned

/-- P is now the infinite product for independent subset bits, rather than an
unspecified spectral limit. Its expectation is over partitions, after maximizing. -/
theorem partition_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ρ : ℕ → ℝ} {x : ℕ → ℕ}
    {N : ℕ → Ω → ℕ} {p : Ω → ℕ → ℝ} {H : Ω → ℝ}
    (tilt : ∀ i, Tilt μ (N i) ρ (x i))
    (size : ∀ i, 0 < Real.log (x i)) (grows : Tendsto x atTop atTop)
    (alignment : ∀ᵐ ω ∂μ, Nonempty (Aligned (fun i => N i ω) (rescale x) (p ω)))
    (meas : Measurable (fun z : Ω × ℝ => bits (p z.1) z.2))
    (peak : ∀ᵐ ω ∂μ, IsLUB (insert 0 (Set.range (invert (bits (p ω))))) (H ω))
    (measH : Measurable H) (nnH : 0 ≤ᵐ[μ] H)
    {a w : ℝ} (hw : 0 < w)
    (main : Tendsto (fun i => total ρ (x i) / ((x i:ℝ)*(Real.log (x i))^3)) atTop (𝓝 a))
    (est : PairEstimate ρ x) :
    sqInt μ H ∧
    Tendsto (fun i => target ρ (x i) w / ((x i:ℝ)*Real.log (x i))) atTop
      (𝓝 (a * (w^2 * second μ H))) := by
  refine transfer (μ := μ) (P := fun z => bits (p z.1) z.2)
    ⟨N,tilt,size,grows,meas,?_,?_,peak,measH,nnH⟩ hw main est
  · intro z
    by_cases h : Multipliable (fun j => bit z.2 (p z.1 j))
    · apply le_of_tendsto h.tendsto_prod_tprod_nat.norm
      filter_upwards with J
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => bit_norm _ _)
    · simp [bits,tprod_eq_one_of_not_multipliable h]
  · intro u
    filter_upwards [alignment] with ω h
    obtain ⟨A⟩ := h
    exact A.point u
end DeltaLimit
