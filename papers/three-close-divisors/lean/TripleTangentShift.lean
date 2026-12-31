import TripleTangentMoment
namespace TripleCount.Occupation
open Real MeasureTheory Set Tangent
noncomputable section

def boundary (d : ℕ → ℝ) (i : ℕ) := meanSum d (i+1)

lemma shiftBefore {c t x : ℝ} {F f : ℝ → ℝ}
    (eq : ∀ y, 0 ≤ y → F (y+c) = f y) (pos : 0 ≤ x+t) :
    before c F (x+(c+t)) = ahead t f x := by
  rw [ahead,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le pos,before,
    show x+(c+t) = x+t+c by ring,←intervalIntegral.integral_of_le (by linarith : c ≤ x+t+c)]
  have q := intervalIntegral.integral_comp_add_right (a:=0) (b:=x+t) F c
  rw [zero_add] at q
  rw [←q]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le pos] at hy
  exact eq y hy.1

lemma shiftRows (d : ℕ → ℝ) {n : ℕ} (hd : ∀ i ≤ n, 0 < d i) (x : ℝ) (px : 0 ≤ x) :
    let b := boundary d
    past b (b 0) n (x+b n) = (rows d mark n).1 x ∧
    weightedPast b n (x+b n) = (rows d mark n).2 x := by
  induction n generalizing x with
  | zero =>
    dsimp only
    simp [weightedPast,current,past,rows,mark,px]
  | succ n ih =>
    let b := boundary d
    have step : b (n+1) = b n + d (n+1) := Finset.sum_range_succ _ _
    have z := ih (fun i hi => hd i (by omega))
    have p := add_nonneg px (hd _ le_rfl).le
    have f : past b (b 0) (n+1) (x+b (n+1)) = (rows d mark (n+1)).1 x := by
      rw [past,step]
      exact shiftBefore (fun y hy => (z y hy).1) p
    refine ⟨f,?_⟩
    change weightedPast b (n+1) (x+b (n+1)) = _
    rw [weightedPast]
    dsimp only
    rw [current,f,add_sub_cancel_right,max_eq_right px,step,
      shiftBefore (fun y hy => (z y hy).2) p]
    rfl

lemma shiftIntegral {f F : ℝ → ℝ} {c : ℝ} (int : IntegrableOn F (Ioi c))
    (eq : ∀ x, 0 ≤ x → F (x+c) = f x) :
    IntegrableOn f (Ici 0) ∧ (∫ x in Ici 0, f x) = ∫ y in Ioi c, F y := by
  let e := MeasurableEquiv.addRight c
  have mp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_add_right _ _
  have h : (Ioi (0:ℝ)).indicator f = (Ioi c).indicator F ∘ e := by
    ext x
    change (Ioi (0:ℝ)).indicator f x = (Ioi c).indicator F (x+c)
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx),Set.indicator_of_mem
        (mem_Ioi.mpr (show c < x+c by linarith)),eq x hx.le]
    · rw [Set.indicator_of_notMem (mt mem_Ioi.mp hx),
        Set.indicator_of_notMem (mt mem_Ioi.mp (show ¬c < x+c by linarith))]
  rw [integrableOn_Ici_iff_integrableOn_Ioi,←integrable_indicator_iff measurableSet_Ioi,
    integral_Ici_eq_integral_Ioi,←integral_indicator measurableSet_Ioi,
    ←integral_indicator (measurableSet_Ioi (a:=c)),h]
  exact ⟨mp.integrable_comp_of_integrable ((integrable_indicator_iff measurableSet_Ioi).mpr int),
    mp.integral_comp' _⟩
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.shiftRows
