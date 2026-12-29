import Rigidity.CutInputs
import Rigidity.TreeGrowth
import Rigidity.Collision
import Rigidity.RootExistence

/-! Conditional counterexample to FGK Conjecture 1. There is no
arithmetic transference, conjectured value of β, or exponent hypothesis
among the inputs of the final theorem. -/
namespace Rigidity
open Filter Real

theorem cut_realization_of_flags (laws : cutFlags) (transfer : fullStrictTransfer) :
    cutRealization := by
  intro B T ht
  obtain ⟨r,F,hf⟩ := laws B T ht
  have hk : 2 ≤ leafCount T := by
    have hp (t : BinaryTree) : 1 ≤ leafCount t := by
      induction t with
      | leaf => exact le_rfl
      | fork l r hl hr => rw [leafCount]; omega
    cases T with
    | leaf => exact False.elim (ht.2.2.not_ge ht.2.1)
    | fork l r => simpa only [leafCount] using Nat.add_le_add (hp l) (hp r)
  exact transfer _ hk r F _ hf

theorem beta_of_cuts (realize : cutRealization) {k : ℕ} (hk : 2 ≤ k) :
    (1751/40000 : ℝ) * (k:ℝ)^(-(76/27 : ℝ)) ≤ beta k := by
  obtain ⟨T,hT,hK⟩ := cut_for_every_k hk
  have hg := realize _ T hT
  apply le_trans _ (beta_antitone hK)
  rw [← treeBeta_eq_beta]
  have hl := le_csSup (s := {c | treeGood (leafCount T) c})
    ⟨1,fun _ h => h.2.1.le⟩ hg
  exact le_trans (by unfold freezeRatio; exact le_of_eq (by ring)) hl

theorem beta_regular_of_cuts (realize : cutRealization) {k : ℕ} (hk : 2 ≤ k) :
    0 < beta k ∧ beta k < 1 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact ⟨lt_of_lt_of_le (by positivity) (beta_of_cuts realize hk), beta_lt_one hk⟩

theorem conjectureOne_iff_at_root {x : ℝ} (hx : rootEquation x) :
    conjectureOne ↔ conjectureOneAt x := by
  refine ⟨?_,fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,he⟩
  exact (fgk_root_existsUnique.unique hy hx) ▸ he

theorem zetaMinus_of_power {a C z : ℝ} (hC : 0 < C) (hz : 0 < z) (hza : z*a < 1)
    (h : ∀ᶠ k : ℕ in atTop, C * (k : ℝ)^(-a) ≤ beta k) : (z : EReal) ≤ zetaMinus := by
  have ht : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h,eventually_ge_atTop (2:ℕ),
    ht.eventually (eventually_ge_atTop ((-z * log C) / (1-z*a)))] with k hk hk1 he
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp := mul_pos hC (rpow_pos_of_pos hkp (-a))
  have hb := hp.trans_le hk
  have hlog := log_le_log hp hk
  rw [log_mul hC.ne' (by positivity),log_rpow hkp] at hlog
  unfold growthRatio
  have hu := beta_lt_one hk1
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hk1,hb.ne'⟩), ite_eq_right hu.ne]
  have hd : 0 < log (1/beta k) := log_pos ((lt_div_iff₀ hb).2 (by simpa using hu))
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hd,one_div, log_inv]
  rw [div_le_iff₀ (by linarith : 0 < 1-z*a)] at he
  linarith [mul_le_mul_of_nonneg_left hlog hz.le]

theorem zeta_bounds_of_cuts (realize : cutRealization) :
    ((0.355:ℝ) : EReal) ≤ zetaMinus ∧ zetaMinus ≤ zetaPlus := by
  refine ⟨zetaMinus_of_power (a := 76/27) (C := 1751/40000)
    (by norm_num) (by norm_num) (by norm_num) ?_, liminf_le_limsup⟩
  exact (eventually_ge_atTop (2:ℕ)).mono fun _ hk => beta_of_cuts realize hk

theorem gap_of_cuts (realize : cutRealization) :
    ∃! x : ℝ, rootEquation x ∧ etaFGK x < 0.354 ∧
      ((0.355:ℝ) : EReal) ≤ zetaPlus := by
  obtain ⟨x,hx,hu⟩ := fgk_root_existsUnique
  obtain ⟨hl,hh⟩ := zeta_bounds_of_cuts realize
  exact ⟨x,⟨hx,eta_lt_354 hx,hl.trans hh⟩,fun y hy => hu y hy.1⟩

theorem not_conjectureOne_of_cuts (realize : cutRealization) : ¬ conjectureOne := by
  rintro ⟨x,hx,he,he'⟩
  obtain ⟨y,⟨hy,hl,hu⟩,_⟩ := gap_of_cuts realize
  have hxy := fgk_root_existsUnique.unique hx hy
  rw [he,he',hxy,EReal.coe_le_coe_iff] at hu
  linarith

theorem not_conjectureOne_of_flags (laws : cutFlags) (transfer : fullStrictTransfer) :
    ¬ conjectureOne :=
  not_conjectureOne_of_cuts (cut_realization_of_flags laws transfer)

end Rigidity
