import PairCurveDual

/-! Two elementary lifts, first to the auxiliary curve then back to
the original curve. Elimination gives the quartic expression. -/
namespace PairSingular.Curve

private theorem first_lift {x y : ℚ} (xp : 0 < x) (sq : IsSquare x)
    (ey : y^2=x*(x^2+3*x+9)) :
    ∃ w v : ℚ, 9 < w ∧ v^2=w*(w+3)*(w-9) ∧ (w+3)*(w-9)=4*x*w := by
  obtain ⟨r,rr⟩ := (isSquare_iff_exists_sq _).mp sq
  have rn : r ≠ 0 := by
    intro e
    rw [e] at rr
    linarith
  let u := |y/r|
  have uu : u^2=x^2+3*x+9 := by
    unfold u
    rw [sq_abs,div_pow,ey,← rr]
    field_simp
  have up : 3 < u := by
    have pu : 0 ≤ u := abs_nonneg _
    by_contra! h
    nlinarith only [uu,xp,pu,h]
  let w := 3+2*x+2*u
  have wp : 9 < w := by unfold w; linarith
  have e : (w+3)*(w-9)=4*x*w := by
    unfold w
    linear_combination 4*uu
  refine ⟨w,2*w*r,wp,?_,e⟩
  rw [mul_assoc w (w+3),e,mul_pow,← rr]
  ring

private theorem second_lift {w v : ℚ} (wp : 9 < w) (ev : v^2=w*(w+3)*(w-9)) :
    ∃ z y : ℚ, 0 < z ∧ y^2=z*(z^2+3*z+9) ∧ z^2+3*z+9=w*z := by
  obtain ⟨r,rr⟩ := (isSquare_iff_exists_sq _).mp (dual_square wp ev)
  have wp' : 0 < w := by linarith
  let k := |v/r|
  have kk : k^2=(w+3)*(w-9) := by
    unfold k
    rw [sq_abs,div_pow,ev,← rr]
    field_simp
  let z := (w-3+k)/2
  have zp : 0 < z := by unfold z; linarith [show 0 ≤ k from abs_nonneg _]
  have e : z^2+3*z+9=w*z := by
    unfold z
    linear_combination kk/4
  refine ⟨z,r*z,zp,?_,e⟩
  rw [mul_pow,← rr,e]
  ring

def quartic (z : ℚ) := (z^2-9)^2/(4*z*(z^2+3*z+9))

theorem lift {x y : ℚ} (xp : 0 < x) (sq : IsSquare x) (ey : y^2=x*(x^2+3*x+9)) :
    ∃ z u : ℚ, 0 < z ∧ z ≠ 3 ∧ u^2=z*(z^2+3*z+9) ∧ x = quartic z := by
  obtain ⟨w,v,wp,ev,e⟩ := first_lift xp sq ey
  obtain ⟨z,u,zp,eu,d⟩ := second_lift wp ev
  have ez : x = quartic z := by
    unfold quartic
    rw [eq_div_iff (by positivity), d]
    calc
      _ = 4*x*w*z^2 := by ring
      _ = (w+3)*(w-9)*z^2 := by rw [e]
      _ = ((w*z)+3*z)*((w*z)-9*z) := by ring
      _ = (z^2-9)^2 := by rw [← d]; ring
  have zn : z ≠ 3 := by
    intro h
    rw [ez,h] at xp
    norm_num [quartic] at xp
  exact ⟨z,u,zp,zn,eu,ez⟩

end PairSingular.Curve
