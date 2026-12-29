import Rigidity.MemoryMoment

/-! A strict spectral test at s bounds the true exponent by s/(1+s).
No uniform control of eigenvectors as s approaches the root is needed. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {L : SplitRows k} {p : Prices k} {u v w : Slot k}
  {I : Type} {A : I → Type} {M : SpectralRows I A} {c : I → ℝ} {z s d : ℝ}

theorem memory_card (hp : ∀ i, 0 < p i) (hs : 0 < s) {y : ℝ} (hy : 0 < y) :
    (k:ℝ)-1 ≤ (∑ i, p i)/y + y^s * ∑ i, (p i)^(-s) := by
  have h (i) (_ : i ∈ univ) : (1:ℝ) ≤ p i/y + y^s*(p i)^(-s) := by
    rcases le_total y (p i) with h|h
    · exact le_add_of_le_of_nonneg ((one_le_div hy).mpr h)
        (mul_nonneg (by positivity) (rpow_nonneg (hp i).le _))
    apply le_add_of_nonneg_of_le (div_nonneg (hp i).le hy.le)
    rw [rpow_neg (hp i).le,←div_eq_mul_inv,one_le_div (rpow_pos_of_pos (hp i) s)]
    exact rpow_le_rpow (hp i).le h hs.le
  have hu := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at hu
  simp only [div_eq_mul_inv, ←sum_mul] at hu ⊢
  apply le_trans _ hu
  simp only [card_univ,Fintype.card_fin]
  rw [sub_le_iff_le_add]
  exact_mod_cast (show k ≤ k-1+1 by omega)

theorem memory_cost (hk : 2 ≤ k) (hp : ∀ i, 0 < p i)
    (hb : beta k = 1/(1+∑ i, p i)) (hz : limitingExponent z) :
    ∑ i, p i ≤ 100*((k:ℝ)-1)^(1/z) := by
  have h₀ : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have h₁ : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (hp i).le
  have h := (fixed_rate_of_restriction restrict_rule hz k hk).1
  rw [hb,neg_div,rpow_neg h₀.le,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith only [h]

theorem memory_cost_power (hk : 2 ≤ k) (hp : ∀ i, 0 < p i)
    (hb : beta k = 1/(1+∑ i, p i)) (hz : limitingExponent z)
    (hs : 0 < s) {C : ℝ} (hm : ∑ i, (p i)^(-s) ≤ C) :
    ((k:ℝ)-1)^(1-(1/z-1)*s) ≤ 2*200^s*C := by
  let m := (k:ℝ)-1
  have hm' : 0 < m := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  let y := 200*m^(1/z-1)
  have hy : 0 < y := by unfold y; positivity
  have h₁ : (∑ i, p i)/y ≤ m/2 := by
    apply (div_le_iff₀ hy).mpr
    apply (memory_cost hk hp hb hz).trans_eq
    unfold y
    rw [rpow_sub hm',rpow_one]
    change 100 * m^(1/z) = _
    field_simp
    ring
  have h₂ : m/2 ≤ y^s * C := by
    have h₃ : m ≤ _ := memory_card hp hs hy
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ y^s)]
  unfold y at h₂
  rw [mul_rpow (by norm_num) (by positivity),←rpow_mul hm'.le] at h₂
  change m^(1-(1/z-1)*s) ≤ _
  rw [rpow_sub hm',rpow_one,div_le_iff₀ (by positivity)]
  linarith only [h₂]

variable [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem memoryEmbedding.strict (h : memoryEmbedding M) (hz : limitingExponent z) (hs : 0 < s)
    (hM : M.value s < 1) : z ≤ s/(1+s) := by
  by_contra! ht
  have hz' := hz.1
  have hr : 0 < 1-(1/z-1)*s := by
    rw [div_lt_iff₀ (by positivity)] at ht
    field_simp
    linarith only [ht]
  obtain ⟨C,_,hc⟩ := h.moment hs hM
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (((tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_gt_atTop (2*200^s*C)))).exists
  obtain ⟨p,hp,hb,hc'⟩ := hc (m+1) (by omega)
  have hh := memory_cost_power (k:=m+1) (by omega) (fun i => zero_lt_one.trans_le (hp i))
    hb hz hs hc'
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh
  exact hm'.not_ge hh

theorem memoryEmbedding.upper (h : memoryEmbedding M) (hz : limitingExponent z)
    (hd : 0 < d) (hr : M.value d = 1) : z ≤ d/(1+d) := by
  have ht : Tendsto (fun x : ℝ => x/(1+x)) (𝓝[>] d) (𝓝 (d/(1+d))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.div
      (tendsto_const_nhds.add tendsto_id) (by positivity : (1:ℝ)+d ≠ 0)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hdx : d < x := hx
  exact h.strict hz (hd.trans hdx) ((M.decreasing hdx).trans_eq hr)

theorem memory_approximation (h : memoryEmbedding M) (hz : limitingExponent z)
    (hn : 16 ≤ n) (hd : 0 < d) (hr : M.value d = 1)
    (hg : memoryRelaxedGrowth n d) :
    d/(1+d)/(1+42*memoryE n) ≤ z ∧ z ≤ d/(1+d) :=
  ⟨memoryRelaxedBound_proof hz hn hd hg,h.upper hz hd hr⟩

end
end Rigidity
