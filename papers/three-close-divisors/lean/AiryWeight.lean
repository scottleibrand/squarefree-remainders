import AiryDrift
import AiryStart

/-! Realize the rational test as an L² vector uniformly on both grids. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE

def aux (h B : ℝ) := cut (fun x => √h * gauge B (h*x))

variable {ρ : Measure ℝ} {h B l : ℝ}

@[fun_prop] theorem aux_meas (hb : 0 < B) (h : ℝ) : Measurable (aux h B) :=
  ((continuous_const.mul ((continuous_gauge hb).comp
    (continuous_const.mul continuous_id))).measurable).indicator measurableSet_Ici

theorem aux_zero (h B : ℝ) (x : ℝ) (hx : x < 0) : aux h B x = 0 :=
  cut_left hx _

theorem aux_pos (hb : 0 < B) (h x : ℝ) : 0 ≤ aux h B x := by
  rcases le_or_gt 0 x with hx|hx
  · rw [aux,cut_right hx]
    exact mul_nonneg (sqrt_nonneg _) (gauge_pos hb _).le
  · rw [aux_zero _ _ x hx]

theorem aux_upper (hb : 0 < B) (h x : ℝ) : |aux h B x| ≤ √h := by
  rw [abs_of_nonneg (aux_pos hb h x)]
  rcases le_or_gt 0 x with hx|hx
  · rw [aux,cut_right hx]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (gauge_le hb _)
  · rw [aux_zero _ _ x hx]; exact sqrt_nonneg _

def series (h : ℝ) (n : ℕ) := 4/(1+h*n)

theorem aux_cell (hB : 1 ≤ B) (hh : 0 < h) (hu : h ≤ 1)
    (n : ℕ) (x : ℝ) (hx : x ∈ times n) :
    aux h B x ^ 2 ≤ series h n - series h (n+1) := by
  have hb := zero_lt_one.trans_le hB
  have xn : (n:ℝ) ≤ x := hx.1
  have px := (Nat.cast_nonneg n).trans xn
  have hn := mul_le_mul_of_nonneg_left xn hh.le
  have k : (1+h*n)*(1+h*↑(n+1 : ℕ)) ≤ 4*(1+B*(h*x)^2) := by
    rw [Nat.cast_succ]
    have u := mul_le_mul (show (1+h*n) ≤ 1+h*x by linarith)
      (show 1+h*(n+1:ℝ) ≤ 2+h*x by linarith) (by positivity) (by positivity)
    linarith only [u,mul_le_mul_of_nonneg_right hB (sq_nonneg (h*x)),sq_nonneg (h*x-1),
      sq_nonneg (2*h*x-1)]
  rw [aux,cut_right px,mul_pow,sq_sqrt hh.le]
  have r := mul_le_of_le_one_right (gauge_pos hb (h*x)).le (gauge_le hb (h*x))
  refine (mul_le_mul_of_nonneg_left ((sq _).trans_le r) hh.le).trans ?_
  unfold gauge series
  have e : 0 < 1+B*(h*x)^2 := by positivity
  have a : 0 < 1+h*n := by positivity
  have b : 0 < 1+h*↑(n+1 : ℕ) := by positivity
  field_simp
  push_cast at *
  linarith only [mul_le_mul_of_nonneg_left k hh.le]

theorem aux_sq (g : Grid ρ) (hB : 1 ≤ B) (hh : 0 < h) (hu : h ≤ 1) :
    Integrable (fun x => aux h B x ^ 2) ρ ∧
      (∫ x, aux h B x ^ 2 ∂ρ) ≤ 4 := by
  let f := fun x => aux h B x ^ 2
  have fn (x : ℝ) : 0 ≤ f x := sq_nonneg _
  have fm : Measurable f := (aux_meas (zero_lt_one.trans_le hB) h).pow_const _
  have fin (n : ℕ) : ρ (times n) ≠ ⊤ := by
    intro e; have a := g n; simp [measureReal_def,e] at a
  have i (n : ℕ) : IntegrableOn f (times n) ρ := by
    refine (integrableOn_const (C := series h n-series h (n+1)) (fin n)).mono'
      fm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s := times n) measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (fn _)]
    exact aux_cell hB hh hu n x hx
  let v := fun n => ∫ x in times n, f x ∂ρ
  have vs (n : ℕ) : 0 ≤ v n := integral_nonneg fn
  have ub (n : ℕ) : v n ≤ series h n-series h (n+1) := by
    have a := setIntegral_mono_on (i n) (integrableOn_const (fin n)) measurableSet_Ico
      (aux_cell hB hh hu n)
    rw [setIntegral_const,g n,one_smul] at a
    exact a
  have bnd (n : ℕ) : ∑ j ∈ Finset.range n, v j ≤ 4 := by
    refine (Finset.sum_le_sum (s := Finset.range n) (fun j _ => ub j)).trans ?_
    rw [Finset.sum_range_sub']
    have e : series h 0 = 4 := by simp [series]
    rw [e]; exact sub_le_self _ (by unfold series; positivity)
  have j := integrableOn_iUnion_of_summable_integral_norm i (by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (fn _)]
    exact summable_of_sum_range_le vs bnd)
  have e : f = (Ici (0:ℝ)).indicator f := by
    funext x
    rcases le_or_gt 0 x with hx|hx
    · exact (indicator_of_mem (show x ∈ Ici 0 from hx) _).symm
    · simp [f,aux_zero h B x hx,hx]
  change Integrable f ρ ∧ (∫ x, f x ∂ρ) ≤ 4
  conv_lhs => rw [e,integrable_indicator_iff measurableSet_Ici,← times_union]
  refine ⟨j,?_⟩
  rw [e,integral_indicator measurableSet_Ici,← times_union,
    integral_iUnion (s := times) (fun _ => measurableSet_Ico) times_disjoint j]
  exact Real.tsum_le_of_sum_range_le vs bnd

theorem aux_mem (g : Grid ρ) (hB : 1 ≤ B) (hh : 0 < h) (hu : h ≤ 1) :
    MemLp (aux h B) 2 ρ :=
  (memLp_two_iff_integrable_sq (aux_meas (zero_lt_one.trans_le hB) h).aestronglyMeasurable).mpr
    (aux_sq g hB hh hu).1

theorem aux_pair (g : Grid ρ) (hB : 1 ≤ B) (hh : 0 < h) (hu : h ≤ 1) (v : Space ρ) :
    pair (aux h B) v ≤ 2*‖v‖ := by
  let f := aux_mem g hB hh hu
  have a : ‖f.toLp _‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [square_pair]; exact (aux_sq g hB hh hu).2.trans (by norm_num)
  exact (pair_bound f v).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

#print axioms aux_cell
#print axioms aux_sq
#print axioms aux_pair
end AiryODE

namespace AiryODE
variable {B l h : ℝ}

def priceAux (B l : ℝ) := 1+B*(2/l)^2

theorem priceAux_pos (hb : 0 < B) (l : ℝ) : 0 < priceAux B l := by
  unfold priceAux; positivity

theorem exp_gauge (hl : 0 < l) (hb : 0 < B) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(l*t)) ≤ priceAux B l * gauge B t := by
  have r : t ≤ (2/l)*exp (l*t/2) := by
    field_simp
    linarith [add_one_le_exp (t*l/2)]
  have s := pow_le_pow_left₀ ht r 2
  rw [mul_pow,sq (exp _),← exp_add,add_halves] at s
  rw [exp_neg,gauge,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (exp_pos _)]
  unfold priceAux
  linarith only [one_le_exp_iff.mpr (mul_nonneg hl.le ht),mul_le_mul_of_nonneg_left s hb.le]

theorem env_aux (hl : 0 < l) (hb : 0 < B) (hh : 0 < h) (x : ℝ) :
    env h l x ≤ priceAux B l * aux h B x := by
  rcases le_or_gt 0 x with hx|hx
  · rw [env,aux,cut_right hx,cut_right hx,envelopeFn,mul_left_comm (priceAux _ _)]
    exact mul_le_mul_of_nonneg_left (exp_gauge hl hb (mul_nonneg hh.le hx)) (sqrt_nonneg _)
  · simp [env,aux,hx]

#print axioms env_aux
end AiryODE
