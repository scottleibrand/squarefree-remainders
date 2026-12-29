import Rigidity.SpectralRows
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Binary actions force strict decrease and logarithmic Lipschitz
bounds without any irreducibility assumption. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {I : Type} {A : I → Type} (M : SpectralRows I A)
  [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {s t b d : ℝ}

theorem SpectralRows.value_zero : M.value 0 = 2 := by
  apply le_antisymm
  · apply (M.upper 0 (fun _ => zero_lt_one)).trans
    obtain ⟨i,a,e⟩ := M.envelope_mem 0 (fun _ => 1)
    simp [e,SpectralRows.row]
  refine M.lower fun c hc => ?_
  obtain ⟨i,_,hi⟩ := univ.exists_min_image c univ_nonempty
  let a := Classical.arbitrary (A i)
  apply le_trans _ (M.le_envelope 0 c i a)
  rw [le_div_iff₀ (hc i)]
  simp [SpectralRows.row,two_mul]
  exact add_le_add (hi _ (mem_univ _)) (hi _ (mem_univ _))

theorem SpectralRows.value_one : M.value 1 ≤ 4/5 := by
  apply (M.upper 1 (fun _ => zero_lt_one)).trans
  obtain ⟨i,a,e⟩ := M.envelope_mem 1 (fun _ => 1)
  have h (b : Bool) : (M.ratio i a b)⁻¹ ≤ 2/5 := by
    rw [inv_eq_one_div,div_le_iff₀ (M.pos i a b)]
    linarith [(M.bounds i a b).1]
  simp [e,SpectralRows.row]
  rw [rpow_neg (M.pos i a true).le,rpow_neg (M.pos i a false).le,rpow_one,rpow_one]
  linarith [h false,h true]

theorem SpectralRows.factor (hb : 0 < b)
    (h : ∀ i a j, M.ratio i a j ^ (s-t) ≤ b) :
    M.value t ≤ b * M.value s := by
  rw [mul_comm,← div_le_iff₀ hb]
  refine M.lower fun c hc => ?_
  have he : M.envelope t c ≤ b * M.envelope s c := by
    obtain ⟨i,a,e⟩ := M.envelope_mem t c
    apply le_trans _ (mul_le_mul_of_nonneg_left (M.le_envelope s c i a) hb.le)
    rw [e,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hc i).le
    unfold SpectralRows.row
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hc _).le
    apply le_trans _ (mul_le_mul_of_nonneg_right (h i a j)
      (rpow_nonneg (M.pos _ _ _).le _))
    rw [←rpow_add (M.pos _ _ _),show s - t + -s = -t by ring]
  rw [div_le_iff₀ hb,mul_comm]
  exact (M.upper _ hc).trans he

theorem SpectralRows.variation (s t : ℝ) : M.value t ≤ 5^|s-t| * M.value s := by
  apply M.factor (by positivity)
  intro i a j
  have h := M.bounds i a j
  exact (rpow_le_rpow_of_exponent_le (by linarith [h.1]) (le_abs_self _)).trans
    (rpow_le_rpow (M.pos _ _ _).le h.2 (abs_nonneg _))

theorem SpectralRows.value_pos (s : ℝ) : 0 < M.value s := by
  have h := M.variation s 0
  rw [M.value_zero] at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h) (by positivity)

theorem SpectralRows.factor_up (h : s ≤ t) :
    M.value t ≤ (5/2)^(s-t) * M.value s := by
  apply M.factor (by positivity)
  intro i a j
  exact rpow_le_rpow_of_nonpos (by norm_num) (M.bounds _ _ _).1 (sub_nonpos.mpr h)

theorem SpectralRows.decreasing : StrictAnti M.value := by
  intro s t h
  apply (M.factor_up h.le).trans_lt
  apply mul_lt_of_lt_one_left (M.value_pos _)
  exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)


theorem SpectralRows.continuous : Continuous M.value := by
  rw [continuous_iff_continuousAt]
  intro s
  have hv : Tendsto (fun t : ℝ => (5:ℝ)^|s-t|) (𝓝 s) (𝓝 1) := by
    simpa using ((continuous_const.rpow ((continuous_const.sub continuous_id').abs)
      (fun _ => Or.inl (by norm_num : (5:ℝ) ≠ 0)) :
        Continuous (fun t : ℝ => (5:ℝ)^|s-t|)).tendsto s)
  have hu : Tendsto (fun t : ℝ => 5^|s-t| * M.value s) (𝓝 s) (𝓝 (M.value s)) := by
    simpa using hv.mul_const (M.value s)
  have hl : Tendsto (fun t : ℝ => M.value s / 5^|s-t|) (𝓝 s) (𝓝 (M.value s)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x:=M.value s)).div hv one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu _ (M.variation s)
  intro t
  dsimp
  rw [div_le_iff₀ (by positivity),mul_comm,abs_sub_comm]
  exact M.variation t s

theorem SpectralRows.root :
    ∃! d : ℝ, d ∈ Set.Ioo (0 : ℝ) 1 ∧ M.value d = 1 := by
  have h0 : 1 < M.value 0 := by rw [M.value_zero]; norm_num
  have h1 : M.value 1 < 1 := M.value_one.trans_lt (by norm_num)
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' zero_le_one M.continuous.continuousOn
    (show (1:ℝ) ∈ Set.Icc (M.value 1) (M.value 0) from ⟨h1.le,h0.le⟩)
  refine ⟨d,⟨⟨hd.1.lt_of_ne ?_,hd.2.lt_of_ne ?_⟩,he⟩,
    fun y hy => M.decreasing.injective (hy.2.trans he.symm)⟩
  · rintro rfl; exact h0.ne' he
  rintro rfl; exact h1.ne he

theorem SpectralRows.root_policy (h : M.value d = 1) :
    ∃ (σ : ∀ i, A i) (x : I → ℝ) (i : I), (∀ j, x j ∈ Set.Icc 0 1) ∧ x i = 1 ∧
      ∀ j, x j ≤ M.row d x j (σ j) := by
  obtain ⟨σ,x,hx,⟨j,hj⟩,hg⟩ := M.alternative.mp h.ge
  obtain ⟨i,_,hi⟩ := univ.exists_max_image x univ_nonempty
  have hp : 0 < x i := hj.trans_le (hi j (mem_univ j))
  refine ⟨σ,fun j => x j / x i,i,
    fun j => ⟨div_nonneg (hx _) hp.le,(div_le_one hp).mpr (hi _ (mem_univ _))⟩,
    div_self hp.ne',fun j => ?_⟩
  simpa only [SpectralRows.row,div_eq_mul_inv,sum_mul,mul_assoc] using
    div_le_div_of_nonneg_right (hg j) hp.le

end
end Rigidity
