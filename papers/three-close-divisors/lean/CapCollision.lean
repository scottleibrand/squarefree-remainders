import CapAverage
namespace CapHistory
open Real MeasureTheory Set PDF Finset StefGeom
noncomputable section

def fee (w u : ℝ) := (3*w/2) * exp (-u)

theorem feeNN {w : ℝ} (hw : 0 < w) (u : ℝ) : 0 ≤ fee w u := by unfold fee; positivity

lemma markMax (u y : ℝ) : mark u y ≤ 3/(4*exp u) := by
  by_cases z : y ∈ Set.Icc (-exp u) (exp u)
  · rw [mark,indicator_of_mem z,density]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  rw [mark,indicator_of_notMem z]
  positivity

/-- A single affine constraint with nonzero integer coefficient. It
covers both choosing a hit and separating two extensions. -/
theorem smallBall (w : ℝ) (hw : 0 < w) (u : ℝ) (a b : ℤ) (hab : a ≠ b) (x z : ℝ) :
    (∫ y, near w (a*y+x) (b*y+z) ∂(marks u).law) ≤ fee w u := by
  have dg : 1 ≤ |(a:ℝ)-b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)
  have hn : (a:ℝ)-b ≠ 0 := abs_pos.mp (zero_lt_one.trans_le dg)
  let c := (z-x)/((a:ℝ)-b)
  have inside (y : ℝ) (q : |(a:ℝ)*y+x-(b*y+z)| ≤ w) : y ∈ Set.Icc (c-w) (c+w) := by
    have eq : ((a:ℝ)-b)*(y-c) = a*y+x-(b*y+z) := by
      unfold c; rw [mul_sub,mul_div_cancel₀ _ hn]; ring
    rw [← eq,abs_mul] at q
    have j := (le_mul_of_one_le_left (abs_nonneg _) dg).trans q
    rw [abs_le] at j
    exact ⟨by linarith,by linarith⟩
  rw [PDF.eval]
  let F := (Set.Icc (c-w) (c+w)).indicator (fun _ : ℝ => 3/(4*exp u))
  have I : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  calc
    _ ≤ ∫ y, F y := by
      refine integral_mono_of_nonneg ?_ I ?_
      · exact Filter.Eventually.of_forall fun y => mul_nonneg (markNN u y) (nearBounds ..).1
      filter_upwards with y
      change mark u y * near w (a*y+x) (b*y+z) ≤ F y
      unfold near
      split
      next h => simpa [F,inside y h] using markMax u y
      rw [mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    _ = fee w u := by
      unfold F
      rw [integral_indicator_const _ measurableSet_Icc,
        volume_real_Icc,smul_eq_mul, max_eq_left (by linarith : 0 ≤ c+w-(c-w)),fee,exp_neg]
      field_simp
      ring

/-- All possible extensions at the old slots, newest first. -/
def extWords : Word → Finset Word
  | [] => {[]}
  | a::s => (Triple.digit a).biUnion fun b => put b (extWords s)

theorem extMem (a : ℤ) (s v : Word) :
    v ∈ extWords (a::s) ↔ ∃ b ∈ Triple.digit a, ∃ r ∈ extWords s, b::r = v := by
  simp only [extWords,Finset.mem_biUnion,put_mem]

theorem extSum {R : Type*} [AddCommMonoid R] (a : ℤ) (s : Word) (f : Word → R) :
    ∑ v ∈ extWords (a::s), f v = ∑ b ∈ Triple.digit a, ∑ r ∈ extWords s, f (b::r) := by
  have sep : (↑(Triple.digit a) : Set ℤ).PairwiseDisjoint (fun b => put b (extWords s)) :=
    fun _ _ _ _ ne => separate ne _ _
  rw [extWords,sum_biUnion sep]
  simp only [put,sum_map]
  rfl

theorem extSize (a : ℤ) (s : Word) :
    (extWords (a::s)).card = (Triple.digit a).card * (extWords s).card := by
  simpa using extSum a s (fun _ => (1:ℕ))

theorem extNe (s : Word) : (extWords s).Nonempty := by
  rw [← card_pos]
  induction s with
  | nil => simp [extWords]
  | cons a s ih =>
    rw [extSize,Triple.sizes]
    split <;> omega

def hits (w : ℝ) (d q : Word) (h : Hist) := near w (dot d h) (dot q h)

theorem hitsPay (w : ℝ) (d q : Word) : Pay (hits w d q) :=
  Pay.unit (nearMeas w (dotMeas d) (dotMeas q)) (fun _ => nearBounds ..)

def load (w : ℝ) (s q : Word) (h : Hist) := ∑ d ∈ extWords s, hits w d q h

theorem loadPay (w : ℝ) (s q : Word) : Pay (load w s q) :=
  Pay.sum _ (fun d _ => hitsPay w d q)

/-- At the most recent distinct digit charge its whole possible mass.
Matching digits reduce *exactly* to the old row. -/
theorem loadOne (w : ℝ) (hw : 0 < w) (u : ℝ) (a b : ℤ)
    (hb : b ∈ Triple.digit a) (s q : Word) (h : Hist) :
    innerMark u (load w (a::s) (b::q)) h ≤
      load w s q h + (extWords (a::s)).card * fee w u := by
  let F := fun d (y : ℝ) => hits w d (b::q) (push y h)
  have I (d) : Integrable (F d) (marks u).law :=
    ((hitsPay ..).comp (pushMeas.comp (measurable_id.prodMk measurable_const))).int _
  unfold innerMark load
  rw [integral_finsetSum _ (fun d _ => I d), extSum a s]
  have one (d : ℤ) (r : Word) :
      (∫ y, F (d::r) y ∂(marks u).law) ≤
      (if d=b then hits w r q h else 0) + fee w u := by
    by_cases z : d = b
    · subst d
      have eq (y : ℝ) : F (b::r) y = hits w r q h := by
        change near w (b*y+dot r h) (b*y+dot q h) = _
        simp [near,hits]
      simp_rw [eq]
      simp [feeNN hw]
    rw [ite_eq_right_iff.mpr (fun h => (z h).elim),zero_add]
    exact smallBall w hw u d b z (dot r h) (dot q h)
  apply (sum_le_sum (s:=Triple.digit a) (fun d _ =>
    sum_le_sum (s:=extWords s) (fun r _ => one d r))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,extSize,Nat.cast_mul]
  rw [sum_comm (f:=fun d r => if d=b then hits w r q h else 0)]
  simp [hb,mul_assoc]

end
end CapHistory
#print axioms CapHistory.smallBall
#print axioms CapHistory.loadOne
