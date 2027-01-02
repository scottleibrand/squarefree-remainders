import ShrinkPower
noncomputable section
open Filter Topology DeltaLimit Real MeasureTheory Finset
namespace Shrink

lemma mask_range (u : ℝ) : 0 ≤ mask u ∧ mask u ≤ 1 := by
  unfold mask Tent.tent
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := abs_nonneg u
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

lemma symbol_bound (u : ℝ) : |symbol u| ≤ 1 := by
  unfold symbol
  rw [abs_le]
  constructor <;> linarith [mask_range u,mask_range (u/2)]

def mult (u : ℝ) : ℂ := symbol u

theorem mult_eq (u : ℝ) :
    mult u = 2 * Tent.dilate 4 u - 3 * Tent.dilate 2 u + Tent.J u := by
  unfold mult symbol mask Tent.dilate Tent.J
  rw [show u/2/2 = u*(4:ℝ)⁻¹ by ring, div_eq_mul_inv]
  push_cast
  ring

lemma dint {b : ℝ} (hb : 0 < b) (y : ℝ) :
    Integrable (fun u => phase y u * Tent.dilate b u) :=
  phaseInt (Tent.ct.comp (continuous_id.mul_const _)).measurable
    (Tent.ji.comp_mul_right' (inv_ne_zero hb.ne')).norm _

lemma combine (y u : ℝ) : phase y u * mult u =
    2 * (phase y u * Tent.dilate 4 u) - 3 * (phase y u * Tent.dilate 2 u) +
      phase y u * Tent.J u := by rw [mult_eq]; ring

theorem mult_int (y : ℝ) : Integrable (fun u => phase y u * mult u) := by
  simp_rw [combine]
  exact ((((dint (by norm_num : (0:ℝ)<4) y).const_mul (2:ℂ)).sub
    ((dint (by norm_num : (0:ℝ)<2) y).const_mul (3:ℂ))).add
    (phaseInt Tent.ct.measurable Tent.ji.norm _))

theorem kernel (y : ℝ) :
    invert mult y = 2 * invert (Tent.dilate 4) y - 3 * invert (Tent.dilate 2) y +
      invert Tent.J y := by
  have a := (dint (by norm_num : (0:ℝ)<4) y).const_mul (2:ℂ)
  have b := (dint (by norm_num : (0:ℝ)<2) y).const_mul (3:ℂ)
  unfold invert
  simp_rw [combine]
  rw [MeasureTheory.integral_add (f:=fun u => 2 * (phase y u * Tent.dilate 4 u) - 3 * (phase y u * Tent.dilate 2 u)) (g:=fun u => phase y u * Tent.J u) (a.sub b) (phaseInt Tent.ct.measurable Tent.ji.norm y),
    integral_sub a b, integral_const_mul,integral_const_mul]
  simp [Complex.mul_re]

theorem single {x : ℝ} (hx : 1 < x) (i : ℕ) (y : ℝ) :
    2 * blur x (i+2) y - 3 * blur x (i+1) y + blur x i y =
      freq x i * invert mult (y*freq x i) := by
  have a : freq x (i+1) = freq x i * 2 := by unfold freq; ring
  have b : freq x (i+2) = freq x i * 4 := by unfold freq; ring
  unfold blur
  rw [kernel,Tent.scale (by norm_num : (0:ℝ)<4),Tent.scale (by norm_num : (0:ℝ)<2),
    Tent.scale (freq_pos hx (i+2)),Tent.scale (freq_pos hx (i+1)),Tent.scale (freq_pos hx i),a,b]
  simp only [mul_assoc]
  ring

def signal (n : ℕ) (b y : ℝ) :=
  invert (fun u => phi n b u * mult u) (y*b)

private lemma phases (b y d u : ℝ) :
    phase (y*b) u * phase (-d*b) u = phase ((y-d)*b) u := by
  unfold phase wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem signal_eq (n : ℕ) (b y : ℝ) : signal n b y =
    (tau n)⁻¹ * ∑ d ∈ n.divisors, invert mult ((y-log d)*b) := by
  let f (d : ℕ) (u : ℝ) := phase ((y-log d)*b) u * mult u
  have h : (fun u => phase (y*b) u * (phi n b u * mult u)) =
      fun u => ((tau n)⁻¹:ℝ) * (∑ d ∈ n.divisors, f d u : ℂ) := by
    funext u
    unfold phi
    rw [← mul_assoc,mul_left_comm,mul_sum,mul_assoc,sum_mul]
    simp only [phases,f]
  unfold signal invert
  rw [h,integral_const_mul,integral_finsetSum (f:=f) n.divisors (fun d _ => mult_int ((y-log d)*b)),
    Complex.re_ofReal_mul,Complex.re_sum]

theorem fourier {x : ℝ} (hx : 1 < x) (i n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    ann x i n y = freq x i * tau n * signal n (freq x i) y := by
  have ht : 0 < tau n := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  rw [signal_eq,← mul_assoc, mul_assoc (freq x i), mul_inv_cancel₀ ht.ne',mul_one,mul_sum]
  unfold ann flat height Cloud.smooth raw
  simp only [one_mul]
  rw [show ∀ a b c : ℝ, (2*a-b)-(2*b-c)=2*a-3*b+c by intros;ring,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun d _ => single hx i (y-log d))

#print axioms symbol_bound
#print axioms fourier
end Shrink
