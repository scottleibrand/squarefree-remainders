import AiryMarginal

/-! Relate the variation hypothesis to the original compact variance and
charge bounds and the slow-change condition on the two parameters. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE
variable {α A a a' d d' u v K h l b : ℝ}

theorem dilation_mono (ha : 0 < a) (haa : a ≤ a') (hd : 0 < d) (hdd : d ≤ d') :
    dilation a' d ≤ dilation a d' := by
  have hp := ha.trans_le haa
  unfold dilation root3
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div₀ (by linarith) (by linarith) ha haa) (by positivity)

theorem dilation_mem (ha : 0 < α) (hd : 0 < u) (ar : a ∈ Icc α A)
    (dr : d ∈ Icc u v) : dilation a d ∈ Icc (dilation A u) (dilation α v) :=
  ⟨dilation_mono (ha.trans_le ar.1) ar.2 hd dr.1,
    dilation_mono ha ar.1 (hd.trans_le dr.1) dr.2⟩

theorem divide_move (ha : 0 < α) (ha1 : α ≤ a) (ha2 : α ≤ a')
    (hd : 0 < d) (hdv : d ≤ v) (h1 : |a-a'| ≤ K) (h2 : |d-d'| ≤ K) :
    |2*d/a-2*d'/a'| ≤ (2/α+2*v/α^2)*K := by
  have ap := ha.trans_le ha1
  have bp := ha.trans_le ha2
  have kp := (abs_nonneg _).trans h1
  have vp := hd.trans_le hdv
  have e : 2*d/a-2*d'/a' = 2*(d-d')/a' + 2*d*(a'-a)/(a*a') := by field_simp;ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos bp,
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*d),abs_sub_comm a' a,
    abs_of_pos (by positivity : 0 < a*a')]
  have r := mul_le_mul ha1 ha2 ha.le ap.le
  have q := div_le_div₀ (by positivity : 0 ≤ 2*K) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
    ha ha2
  have s := div_le_div₀ (by positivity : 0 ≤ 2*v*K) (mul_le_mul (mul_le_mul_of_nonneg_left hdv (by norm_num : (0:ℝ) ≤ 2))
    h1 (abs_nonneg _) (by positivity)) (mul_pos ha ha) r
  exact (add_le_add q s).trans_eq (by ring)

theorem cube_move {r s : ℝ} (hl : 0 < l) (hr : l ≤ r) (hs : l ≤ s) :
    l^2*|r-s| ≤ |r^3-s^3| := by
  have rp := hl.trans_le hr
  have sp := hl.trans_le hs
  have e : r^3-s^3 = (r^2+r*s+s^2)*(r-s) := by ring
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < r^2+r*s+s^2)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hl.le hr 2).trans
    (by linarith [mul_pos rp sp,sq_nonneg s])) (abs_nonneg _)

def speedCost (α v l : ℝ) := (2/α+2*v/α^2)/l^2

theorem speedCost_pos (ha : 0 < α) (hv : 0 < v) (hl : 0 < l) :
    0 < speedCost α v l := by unfold speedCost;positivity

theorem dilation_move (ha : 0 < α) (ha1 : α ≤ a) (ha2 : α ≤ a')
    (hd : 0 < d) (hd' : 0 < d') (hdv : d ≤ v) (hl : 0 < l)
    (hr : l ≤ dilation a d) (hs : l ≤ dilation a' d')
    (h1 : |a-a'| ≤ K) (h2 : |d-d'| ≤ K) :
    |dilation a d-dilation a' d'| ≤ speedCost α v l*K := by
  have ap := ha.trans_le ha1
  have bp := ha.trans_le ha2
  have q := cube_move hl hr hs
  unfold dilation at q
  rw [root3_pow (by positivity),root3_pow (by positivity)] at q
  rw [speedCost,div_mul_eq_mul_div,le_div_iff₀' (sq_pos_of_pos hl)]
  exact q.trans (divide_move ha ha1 ha2 hd hdv h1 h2)

#print axioms dilation_mem
#print axioms dilation_move
end AiryODE

namespace AiryODE
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ} {m : Model ρ X}
  {A M α u v : ℝ}

/-- Data in the original physical parameters. -/
structure Jump (m : Model ρ X) (α A u v M : ℝ) where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  a : ℝ
  variance : a ∈ Icc α A
  d : ℝ
  charge : d ∈ Icc u v
  centered : (∫ x, m.val x ∂μ) = 0
  variance_eq : (∫ x, m.val x ^ 2 ∂μ) = a
  finite : Integrable (fun x => |m.val x|^3) μ
  third : (∫ x, |m.val x|^3 ∂μ) ≤ M

attribute [instance] Jump.prob

namespace Jump
variable (ha : 0 < α) (hu : 0 < u)

def entry (j : Jump m α A u v M) :
    Entry m (dilation A u) (dilation α v) A M where
  μ := j.μ
  prob := j.prob
  a := j.a
  law := law_of_third m.meas (ha.trans_le j.variance.1) j.variance.2
    j.finite j.centered j.variance_eq j.third
  d := j.d
  pos := hu.trans_le j.charge.1
  scale := dilation_mem ha hu j.variance j.charge

def slow (j : ℕ → Jump m α A u v M) (n : ℕ) (r : ℝ) :=
  ∀ i, i+1 < n → |(j (i+1)).a-(j i).a| ≤ r ∧ |(j (i+1)).d-(j i).d| ≤ r

theorem slow_variation (haA : α ≤ A) (huv : u ≤ v) (j : ℕ → Jump m α A u v M)
    (n : ℕ) {H K T : ℝ} (hh : 0 < H) (hk : 0 ≤ K) (time : n/H^3 ≤ T)
    (speed : slow j n (K/H^3)) :
    Entry.variation (fun i => (j i).entry ha hu) n ≤ speedCost α v (dilation A u)*K*T := by
  let l := dilation A u
  have hl : 0 < l := dilation_pos (ha.trans_le haA) hu
  have sv := speedCost_pos ha (hu.trans_le huv) hl
  have b (i : ℕ) (hi : i ∈ Finset.range (n-1)) :
      |dilation (j (i+1)).a (j (i+1)).d - dilation (j i).a (j i).d| ≤
      speedCost α v l * (K/H^3) := by
    have f := Finset.mem_range.mp hi
    have e := speed i (by omega)
    exact dilation_move ha (j (i+1)).variance.1 (j i).variance.1
      (hu.trans_le (j (i+1)).charge.1) (hu.trans_le (j i).charge.1)
      (j (i+1)).charge.2 hl ((j (i+1)).entry ha hu).scale.1 ((j i).entry ha hu).scale.1 e.1 e.2
  have z := Finset.sum_le_sum b
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  have nn : (↑(n-1 : ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  refine z.trans ((mul_le_mul_of_nonneg_right nn (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left time (by positivity :
    0 ≤ speedCost α v l*K))

#print axioms slow_variation
end Jump
end AiryODE
