import TangentCross
namespace Tangent
open MeasureTheory Real Set Filter
noncomputable section
variable {f g : ℝ → ℝ}

lemma shiftIoi (f : ℝ → ℝ) (a c : ℝ) :
    (∫ y in Ioi a, f y) = ∫ x in Ioi (a-c), f (c+x) := by
  have z := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (Homeomorph.addLeft c).measurableEmbedding f (Ioi a)
  rw [preimage_const_add_Ioi] at z
  exact z.symm

lemma shiftIoc (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ y in Ioc a b, f y) = ∫ x in Ioc (a-c) (b-c), f (c+x) := by
  have z := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (Homeomorph.addLeft c).measurableEmbedding f (Ioc a b)
  rw [preimage_const_add_Ioc] at z
  exact z.symm

lemma shiftTailInt (hf : ∀ a, IntegrableOn f (Ioi a)) (c a : ℝ) :
    IntegrableOn (fun x => f (c+x)) (Ioi a) := by
  have z := ((measurePreserving_add_left volume c).integrableOn_comp_preimage
    (Homeomorph.addLeft c).measurableEmbedding).mpr (hf (a+c))
  rw [preimage_const_add_Ioi,add_sub_cancel_right] at z
  exact z

lemma factorPos (x : ℝ) : 0 < factor x := by
  let y := min 2 (max 1 x)
  have p : 0 < y := lt_min (by norm_num) (lt_max_of_lt_left zero_lt_one)
  have u : 0 < 4-y := sub_pos.mpr ((min_le_left ..).trans_lt (by norm_num))
  exact div_pos (mul_pos u (exp_pos _)) p

lemma cancelFactor {a b p q u v : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hv : 0 < v) (h : v ≤ u) (e : a*(u*p) ≤ b*(v*q)) : a*p ≤ b*q := by
  apply le_of_mul_le_mul_left _ hv
  calc
    _ = a*(v*p) := by ring
    _ ≤ a*(u*p) := by gcongr
    _ ≤ b*(v*q) := e
    _ = _ := by ring

/-- A forward integral step under a line lying above the true boundary. -/
theorem forwardStep {r B a : ℝ} (hr : 0 < r) (hb : a ≤ B)
    (nf : ∀ x, 0 ≤ f x) (mf : Monotone f)
    (h : Falls (fun x => f (B+x)) (fun x => P (r*x))) :
    Falls (fun x => ∫ t in Ioc a (B+r⁻¹+x), f t) (fun x => P (r*x)) := by
  intro x y hx xy
  have m : Monotone (fun x => f (B+x)) := mf.comp (monotone_const.add monotone_id)
  have z := leftFalls h (fun _ => nf _) (fun _ p => (pPos (mul_nonneg hr.le p)).le)
    (fun _ _ => m.intervalIntegrable.1) (pastInt r) (sub_nonpos.mpr hb)
    (x+r⁻¹) (y+r⁻¹) (by positivity) (by linarith)
  dsimp only at z ⊢
  rw [pastMass hr hx,pastMass hr (hx.trans xy)] at z
  rw [shiftIoc f _ _ B,shiftIoc f a (B+r⁻¹+x) B,
    show B+r⁻¹+y-B=y+r⁻¹ by ring,show B+r⁻¹+x-B=x+r⁻¹ by ring]
  exact cancelFactor (setIntegral_nonneg measurableSet_Ioc (fun _ _ => nf _))
    (pPos (by positivity)).le (by positivity) le_rfl z

/-- A backward integral step. The comparison includes the interval at
which the moving lower limit crosses the previous hard boundary. -/
theorem backwardStep {r B a : ℝ} (hr : 0 < r) (hb : a ≤ B)
    (ng : ∀ x, 0 ≤ g x) (ig : ∀ x, IntegrableOn g (Ioi x))
    (h : Falls (fun x => g (B+x)) (fun x => Q (r*x))) :
    Falls (fun x => ∫ t in Ioi (max a (B-r⁻¹+x)), g t) (fun x => Q (r*x)) := by
  intro x y hx xy
  have z := rightFalls h (fun _ => ng _) (fun _ => (qPos _).le) (shiftTailInt ig B)
    (futureInt hr) (sub_nonpos.mpr hb) r⁻¹ x y hx xy
  dsimp only at z ⊢
  rw [futureMass hr,futureMass hr] at z
  have e (w : ℝ) : (∫ t in Ioi (max a (B-r⁻¹+w)), g t) =
      ∫ t in Ioi (max (a-B) (w-r⁻¹)), g (B+t) := by
    rw [shiftIoi g _ B,← max_sub_sub_right,show B-r⁻¹+w-B=w-r⁻¹ by ring]
  rw [e,e]
  exact cancelFactor (setIntegral_nonneg measurableSet_Ioi (fun _ _ => ng _)) (qPos _).le
    (div_pos (factorPos _) hr)
    (div_le_div_of_nonneg_right (factorDecr (by gcongr)) hr.le) z

end
end Tangent
#print axioms Tangent.forwardStep
#print axioms Tangent.backwardStep
