import TripleBallot
namespace TripleCount
open Real MeasureTheory Filter
noncomputable section

def curve (u ρ H : ℝ) (r : ℕ) := r*u - H/2 - ρ*(r:ℝ)^2/H^3

variable {u ρ d H t v : ℝ} {m : ℕ}

lemma parabola (x : ℝ) (hh : 0 < H) (hd : 0 < d) (hρ : 4*(d*u)^2 ≤ ρ) :
    (1+d/H)*(x*u-H/2-ρ*x^2/H^3) ≤ x*(u-d*u/H)-H/4 := by
  have h : 2*d*u*x/H ≤ H/4+ρ*x^2/H^3 := by
    field_simp
    nlinarith only [sq_nonneg (H^2 - 4*d*u*x),
      mul_le_mul_of_nonneg_right hρ (sq_nonneg x)]
  have p : 0 ≤ ρ := (by positivity : 0 ≤ 4*(d*u)^2).trans hρ
  have q : 0 ≤ d/H * (H/2+ρ*x^2/H^3) := by positivity
  simp only [div_eq_mul_inv] at h q ⊢
  linarith only [h,q]

lemma clearance (hu : 0 < u) (hh : 0 < H) (hd : 0 < d)
    (hr : 4*(d*u)^2 ≤ ρ) (lo : m*(u-d*u/H) ≤ t-1) (hi : t-1 ≤ 2*m*u)
    (r : ℕ) : H/(8*u)*(t-1) ≤ r*(t-1)-(m:ℝ)*(1+d/H)*curve u ρ H r := by
  have a := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ H/(8*u))
  rw [show H/(8*u)*(2*m*u) = m*(H/4) by field_simp;ring] at a
  unfold curve
  linarith only [a,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left (parabola (r:ℝ) hh hd hr) (Nat.cast_nonneg (α:=ℝ) m)]

def fraction (d u : ℝ) := 1-exp (-(d/(16*u)))

theorem curvedBallot (hv : 0 < v) (hu : 0 < u) (hd : 0 < d) (hh : d ≤ H)
    (hr : 4*(d*u)^2 ≤ ρ) (ht : 1 < t)
    (lo : m*(u-d*u/H) ≤ t-1) (hi : t-1 ≤ 2*m*u) :
    fraction d u * (∫ x in finishSet (m+1) t, iidWeight v x) ≤
      ∫ x in survive m t (curve u ρ H), iidWeight v x := by
  have hp := hd.trans_le hh
  have b : 1 < 1+d/H := lt_add_of_pos_right _ (by positivity)
  refine le_trans ?_ (ballot hv b (by positivity : 0 < H/(8*u)) ht _
    (fun r _ => clearance hu hp hd hr lo hi r))
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x =>
    Finset.prod_nonneg fun i _ => mul_nonneg hv.le (exp_pos _).le)
  unfold fraction
  apply sub_le_sub_left
  rw [exp_le_exp,neg_le_neg_iff]
  field_simp
  nlinarith

end
end TripleCount
#print axioms TripleCount.curvedBallot

namespace TripleCount
open Filter Real MeasureTheory
noncomputable section

def tailConstant (v d C : ℝ) := fraction d v⁻¹ * (v*exp (-2-2*C^2)) / 2
theorem tailPositive {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (C : ℝ) :
    0 < tailConstant v d C := by
  have h : 0 < fraction d v⁻¹ := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  unfold tailConstant
  positivity

/-- Simultaneous terminal window, forward parabola and both reverse bounds.
D is independent of the length, curvature scale and endpoint location. -/
theorem freeTail {v a b d ρ : ℝ} (hv : 0 < v) (pa : 0 < a) (pb : 0 < b)
    (short : v*a < 1) (long : 1 < v*b) (hd : 0 < d)
    (curv : 4*(d*v⁻¹)^2 ≤ ρ) (C : ℝ) :
    ∀ᶠ D in atTop, ∀ (m : ℕ), 0 < m → ∀ H t : ℝ, d ≤ H → 1 < t →
      (m:ℝ)/2 ≤ v*(t-1) → (∀ y ∈ Set.Icc (t-1) t, (v*y-m)^2 ≤ C^2*m) →
      m*(v⁻¹-d*v⁻¹/H) ≤ t-1 → t-1 ≤ 2*m*v⁻¹ →
      ∃ E : Set (Times (m+1)), MeasurableSet E ∧ E ⊆ finishSet (m+1) t ∧
        (∀ x ∈ E, ∀ r ≤ m, curve v⁻¹ ρ H r ≤ partialTime x r) ∧
        (∀ x ∈ E, ∀ r, ∀ hr : r ≤ m+1, a*r-D ≤ reverseSum x hr ∧ reverseSum x hr ≤ b*r+D) ∧
        tailConstant v d C ≤ (∫ x in E, iidWeight v x)*√(m:ℝ) := by
  filter_upwards [uniformReverse hv pa pb short long (tailPositive hv hd C)] with D h
  intro m hm H t hh ht l n lo hi
  let A := survive m t (curve v⁻¹ ρ H)
  have ma : MeasurableSet A := (finishMeas _ _).diff (lostMeas _ _ _)
  have sub : A ⊆ finishSet (m+1) t := fun _ u => u.1
  refine ⟨retainEnd m t v a b D A,ma.diff ((outsideMeas _ _ _ _ _).union
    (outsideMeas _ _ _ _ _)),fun x hx => sub hx.1,
    fun x hx => surviveSpec hx.1,fun x hx _ hr => retainSpec short long pa pb sub hx hr,?_⟩
  refine le_trans ?_ (h m t A ma)
  have p : 0 ≤ fraction d v⁻¹ := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have c := mul_le_mul_of_nonneg_left (endpointProbability hm hv l n).1 p
  have z := mul_le_mul_of_nonneg_right (curvedBallot hv (inv_pos.mpr hv) hd hh curv ht lo hi)
    (sqrt_nonneg (m:ℝ))
  unfold A tailConstant
  unfold finishSet at z
  linarith only [z,c]
end
end TripleCount
#print axioms TripleCount.tailPositive
#print axioms TripleCount.freeTail
