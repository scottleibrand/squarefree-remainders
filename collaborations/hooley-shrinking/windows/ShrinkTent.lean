import ShrinkTail

noncomputable section
open Filter Topology DeltaLimit Real MeasureTheory
namespace Shrink

def lip := 2*π * ∫ z, ‖Tent.J z‖
theorem lip_nn : 0 ≤ lip :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)

lemma kernel_lip (a b : ℝ) : |invert Tent.J a - invert Tent.J b| ≤ lip*|a-b| := by
  have it (y) := phaseInt Tent.ct.measurable Tent.ji.norm y
  rw [invert,invert,← Complex.sub_re,← integral_sub (it a) (it b)]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  rw [lip,mul_right_comm,← integral_const_mul]
  apply integral_mono ((it a).sub (it b)).norm (Tent.ji.norm.const_mul _)
  intro u
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,norm_mul]
  rcases le_or_gt 1 |u| with h|h
  · simp [Tent.outside h]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (wave_dist _ _).trans ((min_le_right _ _).trans ?_)
  rw [← mul_sub,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h.le) (abs_nonneg _)

def freq (x : ℝ) (i : ℕ) := (2:ℝ)^i / log x
def blur (x : ℝ) (i : ℕ) := invert (Tent.dilate (freq x i))
def height (x : ℝ) (i n : ℕ) := (raw n).smooth (blur x i)
def slope (i : ℕ) := lip*((2:ℝ)^i)^2

lemma freq_pos {x : ℝ} (hx : 1 < x) (i : ℕ) : 0 < freq x i :=
  div_pos (by positivity) (log_pos hx)

lemma move {x a b : ℝ} (hx : 1 < x) (i n : ℕ) (hab : |a-b| ≤ 1) :
    height x i n a - height x i n b ≤ slope i / (log x)^2 * tau n := by
  have hf := freq_pos hx i
  have hn := lip_nn
  unfold height Cloud.smooth raw
  dsimp only
  rw [one_mul,one_mul,← Finset.sum_sub_distrib]
  have est (d : ℕ) (_ : d ∈ n.divisors) :
      blur x i (a-log d) - blur x i (b-log d) ≤ slope i / log x ^ 2 := by
    rw [blur,Tent.scale hf,Tent.scale hf,← mul_sub]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (kernel_lip _ _)) hf.le).trans ?_
    rw [← sub_mul,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hf]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hf.le hab) hn) hf.le).trans_eq ?_
    unfold slope freq
    ring
  simpa [tau,mul_comm] using Finset.sum_le_card_nsmul _ _ _ est

theorem tails {w : ℝ → ℝ} {m : ℝ → ℕ}
    (fine : Tendsto (fun x => w x * freq x (m x)) atTop atTop)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x in atTop, 1-d ≤ ∫ z in Set.Icc (-(d*w x)) (d*w x), blur x (m x) z := by
  let s (t : ℝ) := Set.Icc (-t) t
  have mono : Monotone s := fun _ _ h => Set.Icc_subset_Icc (neg_le_neg h) h
  have all : (⋃ t, s t) = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨|x|,neg_abs_le x,le_abs_self _⟩
  have lim := tendsto_setIntegral_of_monotone (fun t => show MeasurableSet (s t)
    from measurableSet_Icc) mono (Tent.noise.int.integrableOn)
  rw [all,setIntegral_univ,Tent.noise.prob] at lim
  have goal := (lim.comp (fine.const_mul_atTop hd)).eventually_const_lt
    (show 1-d < 1 by linarith)
  filter_upwards [goal,eventually_gt_atTop (1:ℝ)] with x h hx
  rw [blur,Tent.area (freq_pos hx _),mul_assoc]
  exact h.le

#print axioms move
#print axioms tails
end Shrink
