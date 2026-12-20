import AtomEscape
import AtomZeroQuestion

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma count_range (k n : ℕ) : 0 ≤ actual k n ∧ actual k n ≤ 1 := by
  rw [actual_eq]
  refine ⟨div_nonneg (total_low ..) (by positivity),?_⟩
  by_cases h : (Nat.log 2 n:ℝ)^k = 0
  · simp [h]
  exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr (total_high ..)

lemma zero_obstruction (h : Obstruction n) : actual 1 n = 0 := by
  have noRep (i : ℕ) : ¬ represents n [1+i] := by
    rintro ⟨_,l,s⟩
    apply obs_failure h (1+i) _ (by simpa [shift] using s)
    simpa [shift] using l
  rw [actual_eq,Representation.total,tuples_sum]
  simp [tuples,no (noRep _)]

lemma small_eq (X : ℕ) (z : ℝ) :
    smallRate z X = Branch.freq X (fun n => Odd n ∧ actual 1 n ≤ z) := by
  unfold smallRate Branch.freq Branch.count
  congr 3
  ext n
  simp

lemma obstruction_below (X : ℕ) (zp : 0 ≤ z) :
    Branch.rate Obstruction X ≤ smallRate z X := by
  rw [small_eq,Branch.rate]
  apply Branch.freq_mono
  rintro n _ ⟨o,ob⟩
  exact ⟨o,(zero_obstruction ob).trans_le zp⟩

lemma few_boundary (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ η →
      smallRate z X ≤ Branch.rate Obstruction X + ε := by
  obtain ⟨D,large⟩ := exists_nat_gt (1/(ε/2))
  have dp : 0 < D := by exact_mod_cast (show (0:ℝ) < D from lt_trans (by positivity) large)
  have h : 1/(D:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (half_pos ep)).mp large.le
  let T := (modulus D).totient
  have tp : 0 < T := (common_cycle D).1
  refine ⟨1/(T:ℝ)/4,by positivity,?_⟩
  filter_upwards [few_near dp (common_cycle D) (half_pos ep)] with X small
  intro z _ le
  rw [small_eq]
  refine le_trans (freq_cover (G:=Branch.oddsOnly Obstruction)
    (H:=nearMiss (1/(T:ℝ)/4)) X ?_) (add_le_add le_rfl (small.trans (by linarith only [h])))
  rintro n ⟨o,g⟩
  by_cases ob : Obstruction n
  · exact Or.inl ⟨o,ob⟩
  exact Or.inr ⟨o,ob,g.trans le⟩

lemma near_limit (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v))
    (hp : ∀ X, 0 ≤ f X) (t : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun X => smallRate (f X) X) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨η,yp,g⟩ := few_boundary (half_pos ep)
  filter_upwards [g, t.eventually (gt_mem_nhds yp), Metric.tendsto_nhds.mp lim _ (half_pos ep)]
    with X bd lo h
  rw [Real.dist_eq,abs_lt] at h ⊢
  have a := bd _ (hp X) lo.le
  have b := obstruction_below X (hp X)
  constructor <;> linarith

end
end LocalLaw
