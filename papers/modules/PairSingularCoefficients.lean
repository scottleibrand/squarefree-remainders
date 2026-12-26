import PairSingularCertificate
import Mathlib.Data.Rat.Sqrt

/-! For distinct rational pole pairs the two coefficients in the
linear identity cannot both vanish. The pair centers differ, and
their normalized half-widths are a and b. Write x=a²+b², y=a²−b².
Eliminating y² from two quadratics leaves only three candidate sums x
and two irreducible quadratics. -/
namespace PairSingular.Cert

private theorem quadratic {a b c d e f m : ℚ}
    (p : a*m^2+b*m+c = 0) (q : d*m^2+e*m+f = 0) :
    (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e) = 0 := by
  have h : a*f-c*d = -m*(a*e-b*d) := by linear_combination a*q - d*p
  have h' : b*f-c*e = m^2*(a*e-b*d) := by linear_combination b*q - e*p
  rw [h,h']
  ring

private theorem three_cases {x m : ℚ} (p : A x m = 0) (q : B x m = 0) :
    x=1 ∨ x=1/2 ∨ x=13/18 := by
  have linear : (-81*x-126)*m^2 + (108*x^3+558*x^2-118*x-54)*m +
      (-x*(2*x-1)*(6*x+1)*(42*x-1)) = 0 := by unfold A at p; linear_combination p
  have other : 189*m^2 + (-504*x^2-72*x+118)*m +
      (288*x^4+144*x^3-180*x^2+16*x+1) = 0 := by unfold B at q; linear_combination q
  have zero : -2592*(x-1)^3*(2*x-1)^2*(18*x-13)*(18*x^2-3*x-7)*(27*x^2-18*x-1) = 0 := by
    linear_combination quadratic linear other
  by_contra! h
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_ zero
  · norm_num
  · exact pow_ne_zero _ (sub_ne_zero.mpr h.1)
  · exact pow_ne_zero _ (by intro eq; exact h.2.1 (by linarith))
  · intro eq
    exact h.2.2 (by linarith)
  · intro eq
    apply (by decide +kernel : ¬IsSquare (57:ℚ))
    exact ⟨12*x-1, by linear_combination -8*eq⟩
  · intro eq
    apply (by decide +kernel : ¬IsSquare (3:ℚ))
    exact ⟨(9*x-3)/2, by linear_combination -3*eq/4⟩

private theorem impossible {x y : ℚ} (lt : y^2 ≤ x^2) (yn : y ≠ 0)
    (sep : 2*x-y^2-1 ≠ 0)
    (p : A x (y^2) = 0) (q : B x (y^2) = 0) : False := by
  rcases three_cases p q with eq | eq | eq <;> rw [eq] at p q lt sep <;>
    unfold A at p <;> unfold B at q
  · have : y^2 = 1 := by linear_combination -(189*p + 207*q)/1440
    exact sep (by linarith)
  · have : y^2 = 0 := by linear_combination (189*p + (81/2+126)*q)/234
    exact pow_ne_zero 2 yn this
  · have : y^2 = 128/243 := by
      linear_combination 81*(189*p + (81*(13/18)+126)*q)/(20*243)
    linarith

theorem nonzero {a b x y : ℚ} (width : a ≠ 0 ∨ b ≠ 0)
    (hx : x = a^2+b^2) (hy : y = a^2-b^2)
    (sep : 2*x-y^2-1 ≠ 0) (p : A x (y^2) = 0) : y * B x (y^2) ≠ 0 := by
  intro py
  by_cases yn : y = 0
  · have xp : 0 < x := by rw [hx]; rcases width with h | h <;> positivity
    have pn : 2*x-1 ≠ 0 := by simpa [yn] using sep
    have qn : 6*x+1 ≠ 0 := by linarith
    have rn : 42*x-1 ≠ 0 := by
      intro eq
      apply (by decide +kernel : ¬IsSquare (1/84:ℚ))
      exact ⟨a, by nlinarith⟩
    have zero : x*(2*x-1)*(6*x+1)*(42*x-1) = 0 := by
      unfold A at p
      rw [yn] at p
      linear_combination -p
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero xp.ne' pn) qn) rn zero
  · have lt : y^2 ≤ x^2 := by
      rw [hy,hx]
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    exact impossible lt yn sep p ((mul_eq_zero.mp py).resolve_left yn)

#print axioms PairSingular.Cert.nonzero
end PairSingular.Cert
