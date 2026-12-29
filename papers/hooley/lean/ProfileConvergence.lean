import ProfilePeak
import ProfileStone
import ProfileApprox

/-! The finite-band transfer. Only joint moments of distinct log primes
and the value of the first moment enter the arithmetic input. -/
noncomputable section
open Filter Topology Real Finset DeltaLimit
namespace DivisorProfile

theorem approximant {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ g : Space → ℝ, Continuous g ∧ ∀ x n, Valid x n →
      |bandHeight R x n ^ 2 - g (point x n)| ≤
        12*R^2 * (ε + 3*(2*π*R)*(1 - moment x n 0)) := by
  obtain ⟨F,hF,h⟩ := profile_approx hR he he'
  refine ⟨fun s => peak R (F s)^2,(peak_cont hR hF).pow 2,?_⟩
  intro x n hxn
  let f := phi n (log x)⁻¹
  let k := F (point x n)
  let r := ε + 3*(2*π*R)*(1 - moment x n 0)
  have fc : Continuous f := by unfold f phi phase wave; fun_prop
  have kc : Continuous k := hF.comp (continuous_const.prodMk continuous_id)
  have hp : 0 ≤ r := by
    have := sub_nonneg.mpr (moment_mem hxn 0).2
    unfold r
    positivity
  have d : |peak R f - peak R k| ≤ r*(2*R) :=
    peak_diff hR.le hp fc kc (fun u hu => (h x n hxn u hu).2)
  have sf : peak R f ≤ 1 * (2*R) := peak_bound hR.le zero_le_one (fun _ _ => phi_unit _ _ _)
  have sk : peak R k ≤ 2 * (2*R) := peak_bound hR.le zero_le_two (fun u hu => (h x n hxn u hu).1)
  have s : |peak R f + peak R k| ≤ 6*R := by
    rw [abs_of_nonneg (add_nonneg (peak_nn hR.le fc) (peak_nn hR.le kc))]
    linarith
  rw [band_eq]
  change |peak R f ^ 2 - peak R k ^ 2| ≤ 12*R^2*r
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul s d (abs_nonneg _) (by positivity)).trans_eq (by ring)

def Full : Prop :=
  Tendsto (fun x => average x fun n => moment x n 0) atTop (𝓝 1)

lemma penalty (h : Full) (a b ε : ℝ) :
    Tendsto (fun x => average x fun n => a * (ε + b*(1 - moment x n 0)))
      atTop (𝓝 (a*ε)) := by
  unfold Full at h
  have k := (((h.const_sub 1).const_mul b).const_add ε).const_mul a
  simp only [sub_self,mul_zero,add_zero] at k
  apply k.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
  rw [average_mul,average_add,average_const hx,average_mul,average_sub,average_const hx]

theorem band_of_moments (hm : Joint) (hf : Full) : BandConvergence := by
  intro R hR
  apply by_approx
  intro d hd
  let ε := min 1 (d / (24*R^2))
  have he : 0 < ε := by unfold ε; positivity
  have hε : 12*R^2*ε < d := by
    have b := (le_div_iff₀ (by positivity : 0 < 24*R^2)).mp
      (show ε ≤ d/(24*R^2) from min_le_right _ _)
    linarith
  obtain ⟨g,hg,ha⟩ := approximant hR he (min_le_left _ _)
  refine ⟨fun x => average x fun n => g (point x n),continuous_limit hm hg,?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (penalty hf (12*R^2) (3*(2*π*R)) ε).eventually_lt_const hε] with x hx hk
  exact (average_abs (f:=fun n => bandHeight R x n ^ 2) (g:=fun n => g (point x n))
    (r:=fun n => 12*R^2 * (ε + 3*(2*π*R)*(1 - moment x n 0)))
    (fun n hn => ha x n (valid_of_mem hx hn))).trans hk.le

#print axioms band_of_moments
end DivisorProfile
