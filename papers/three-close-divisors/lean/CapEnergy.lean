import CapDeadline
import CapDigits
namespace CapHistory.Model
open MeasureTheory Finset Real StefGeom Set PowerGate
noncomputable section
variable (M : Model)

def collision {α : Type*} (S : Finset α) (f : α → ℤ) :=
  ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ)^2

theorem seedCost {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    {w : ℝ} (hw : 0 < w) (ne : S.Nonempty)
    (cover : ∀ a ∈ S, Ico ((f a : ℝ)*w) (((f a : ℝ)+1)*w) ⊆ M.seed) :
    w*S.card ≤ length M.seed * (collision S f / S.card) := by
  let I := fun k : ℤ => Ico ((k:ℝ)*w) (((k:ℝ)+1)*w)
  have incl : (⋃ k ∈ S.image f, I k) ⊆ M.seed := by
    intro y hy
    obtain ⟨k,hk,z⟩ := mem_iUnion₂.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    exact cover a ha z
  have sep (a b : ℤ) (h : a < b) : Disjoint (I a) (I b) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    have v : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    exact not_lt.mpr ((mul_le_mul_of_nonneg_right v hw.le).trans hz.1) hy.2
  have dj : Set.PairwiseDisjoint (↑(S.image f)) I := by
    intro a _ b _ h
    rcases lt_or_gt_of_ne h with z|z
    · exact sep _ _ z
    · exact (sep _ _ z).symm
  have m (a : ℤ) : volume (I a) ≠ ⊤ := by unfold I; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have len (a : ℤ) : volume.real (I a) = w := by
    unfold I
    rw [volume_real_Ico,show ((a:ℝ)+1)*w-a*w=w by ring,max_eq_left hw.le]
  have b := measureReal_mono (μ := volume) incl M.compact.measure_lt_top.ne
  rw [measureReal_biUnion_finset dj (fun _ _ => measurableSet_Ico) (fun a _ => m a)] at b
  simp only [len,sum_const,nsmul_eq_mul] at b
  have z : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have c : 0 ≤ collision S f := sum_nonneg fun _ _ => sq_nonneg _
  have e : (S.card:ℝ)^2 ≤ (S.image f).card * collision S f := Triple.energy S f
  rw [← mul_div_assoc, le_div_iff₀ z]
  unfold length
  linarith only [mul_le_mul_of_nonneg_left e hw.le, mul_le_mul_of_nonneg_right b c]

/-- i is the rank of the hit, d the actual number of old disagreements,
k the allowed number. Slack B absorbs the bounded count-cell error. -/
theorem discounted {v δ : ℝ} (D : Two v δ) (hw : v+2*δ ≤ 9867/10000)
    (T t : ℝ) (ht : t ≤ T) (i : ℕ) (last : i+M.horizon = D.N)
    (full : M.horizon ≤ M.K) (k d c m B w C : ℝ)
    (width : 0 < w) (energy : 0 < C)
    (budget : T+c*k+3*m ≤ (i+M.horizon : ℕ)*log 3+B)
    (supply : w*exp (((i:ℝ)-1)*log 3-c*d) ≤ length M.seed * C) :
    M.originalEvent D.gates T D.plan 0 M.horizon i t (initial t) ≤
      D.plan.norm M.horizon i t * M.startCost t *
        exp ((B+log 3-log w)/8) *
        (exp (-3*m/8)*(C*exp (-c*(k-d)))^(1/8:ℝ)) := by
  have z := log_le_log (mul_pos width (exp_pos _)) supply
  rw [log_mul width.ne' (exp_pos _).ne',log_exp,log_mul M.positive.ne' energy.ne'] at z
  rw [Nat.cast_add] at budget
  have endRate : (D.gates (i+M.horizon)).rate = v := by
    simp [last,Two.gates,Two.rate,not_lt.mpr (D.mark.trans D.early.le)]
  have nn : 0 ≤ D.plan.norm M.horizon i t := by
    rw [D.plan.normal _ i t endRate]
    exact mul_nonneg (D.plan.nnCost ..) ((acceptG_law D.gates _ _).pos _)
  have sc : 0 ≤ M.startCost t := by
    have n : 0 ≤ moment M.seed := integral_nonneg (fun _ => sq_nonneg _)
    unfold startCost; positivity
  apply (M.restart D hw T t ht i last full).trans
  rw [mul_assoc (_ * M.startCost t),rpow_def_of_pos (mul_pos energy (exp_pos _)),
    log_mul energy.ne' (exp_pos _).ne',log_exp,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (mul_nonneg nn sc)
end
end CapHistory.Model
#print axioms CapHistory.Model.seedCost
#print axioms CapHistory.Model.discounted
