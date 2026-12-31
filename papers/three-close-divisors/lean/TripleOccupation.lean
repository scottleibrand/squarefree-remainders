import TripleSlices
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

def mark (x : ℝ) := exp (-x)

variable {d : ℕ → ℝ} {n : ℕ}

/-- At fixed final surplus t, integrate over all previous gaps. -/
theorem sectionRows (hd : ∀ i ≤ n, 0 < d i) (t : ℝ) (pt : 0 ≤ t) :
    (∫ _ in paths d n (Icc 0 (t+d n)), (1:ℝ)) = (rows d mark n).1 t ∧
    (∫ x in paths d n (Icc 0 (t+d n)), visits d x+exp (-t)) = (rows d mark n).2 t := by
  induction n generalizing t with
  | zero =>
    have z := add_nonneg pt (hd 0 le_rfl).le
    have e : paths d 0 (Icc 0 (t+d 0)) = Set.univ.pi
        (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
      ext x
      simp [paths,walk,z]
    rw [e]
    have vol : MeasureTheory.volume (Set.univ : Set (Times 0)) = 1 := by
      simpa using (show MeasureTheory.volume (Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ))) = 1 by rw [volume_pi_pi];simp)
    simp [rows,visits,mark,measureReal_def,vol]
  | succ n ih =>
    have p := ih (fun i hi => hd i (by omega))
    let E := Icc 0 (t+d (n+1))
    have pos : E ⊆ Ici (0:ℝ) := Icc_subset_Ici_self
    have bound : E ⊆ Iic (t+d (n+1)) := Icc_subset_Iic_self
    have me : MeasurableSet E := measurableSet_Icc
    have a : (∫ _ in paths d (n+1) E, (1:ℝ)) = ahead (d (n+1)) (rows d mark n).1 t := by
      refine (fibresEq me pos bound n (fun _ _ => 1) continuous_const).trans ?_
      unfold ahead
      apply setIntegral_congr_fun me
      exact fun u hu => (p u hu.1).1
    have b : (∫ x in paths d (n+1) E, visits d x) = ahead (d (n+1)) (rows d mark n).2 t := by
      refine (fibresEq me pos bound n (fun _ y => y) continuous_snd).trans ?_
      unfold ahead
      apply setIntegral_congr_fun me
      exact fun u hu => (p u hu.1).2
    refine ⟨a,?_⟩
    have q := boundedPaths (d:=d) (n:=n+1) bound
    have v : IntegrableOn (visits d) (paths d (n+1) E) :=
      ((visitsCont d).locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set q
    have c : IntegrableOn (fun _ => exp (-t)) (paths d (n+1) E) :=
      integrableOn_const ((measure_mono q).trans_lt isCompact_Icc.measure_lt_top).ne
    have term : (∫ _ in paths d (n+1) E, exp (-t)) =
        ahead (d (n+1)) (rows d mark n).1 t * mark t := by
      rw [←a,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
      rfl
    change (∫ x in paths d (n+1) E, visits d x+exp (-t)) = _
    rw [integral_add v c,b,term]
    rfl

theorem rowIntegrals (hd : ∀ i ≤ n, 0 < d i) (v : ℝ) {E : Set ℝ} {U : ℝ}
    (me : MeasurableSet E) (pos : E ⊆ Ici 0) (bd : E ⊆ Iic U) :
    (∫ x in paths d (n+1) E, exp (-(v*walk d x (n+1)))) =
      (∫ t in E, tilt v (rows d mark n).1 t) ∧
    (∫ x in paths d (n+1) E, exp (-(v*walk d x (n+1)))*visits d x) =
      (∫ t in E, tilt v (rows d mark n).2 t) := by
  constructor
  · refine (fibresEq me pos bd n (fun x _ => exp (-(v*x))) (by fun_prop)).trans ?_
    apply setIntegral_congr_fun me
    intro t ht
    rw [tilt,←(sectionRows hd t (pos ht)).1,←integral_mul_const]
    simp
  · refine (fibresEq me pos bd n (fun x y => exp (-(v*x))*y) (by fun_prop)).trans ?_
    apply setIntegral_congr_fun me
    intro t ht
    dsimp only
    rw [tilt,←(sectionRows hd t (pos ht)).2,integral_const_mul,mul_comm]

end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.rowIntegrals
