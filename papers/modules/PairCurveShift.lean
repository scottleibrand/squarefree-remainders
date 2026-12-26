import PairCurveClass

/-! Every nontrivial positive rational point yields a positive point
with square first coordinate at cost at most three in height. -/
namespace PairSingular.Curve

private theorem square_shift {a b s t : ℚ} (ts : 0 < s+t)
    (ta : a*b=3*t^2) (sb : a^2+3*a*b+9*b^2=27*s^2) :
    let q := 3*(s-t)/(s+t)
    IsSquare q ∧ ∃ y : ℚ, y^2=q*(q^2+3*q+9) := by
  have sm : (a-3*b)^2=27*(s-t)*(s+t) := by linear_combination sb - 9*ta
  have sp : (a+3*b)^2=9*(3*s^2+t^2) := by linear_combination sb + 3*ta
  let r := (a-3*b)/(3*(s+t))
  let q := 3*(s-t)/(s+t)
  have sq : q=r^2 := by
    unfold q r
    rw [div_pow,sm]
    field_simp
    ring
  have qq : q^2+3*q+9 = ((a+3*b)/(s+t))^2 := by
    unfold q
    rw [div_pow (a+3*b),sp]
    field_simp
    ring
  refine ⟨(isSquare_iff_exists_sq _).mpr ⟨r,sq⟩,r*((a+3*b)/(s+t)), ?_⟩
  change (r*((a+3*b)/(s+t)))^2=q*(q^2+3*q+9)
  rw [mul_pow,qq,sq]

theorem shift {x y : ℚ} (xp : 0 < x) (ne : x ≠ 3) (ey : y^2=x*(x^2+3*x+9)) :
    ∃ q z : ℚ, 0 < q ∧ IsSquare q ∧ z^2=q*(q^2+3*q+9) ∧ height q ≤ 3*height x := by
  obtain ⟨a,b,ap,bp,co,fr,h⟩ := parts xp
  rcases classify ap bp co fr ey with sq|⟨t,s,ta,sb⟩
  · exact ⟨x,y,xp,sq,ey,by omega⟩
  have na : a ≠ 3*b := by
    intro eq
    apply ne
    rw [fr,eq]
    push_cast
    field_simp
  obtain ⟨tp,ts,sm⟩ := sizes ap bp na ta sb
  have sr : (t:ℚ) < s := by exact_mod_cast ts
  let q := 3*((s:ℚ)-t)/(s+t)
  have qp : 0 < q := by unfold q; positivity
  obtain ⟨sq,z,e⟩ := square_shift (a:=a) (b:=b) (s:=s) (t:=t)
    (by positivity) (by exact_mod_cast ta) (by exact_mod_cast sb)
  refine ⟨q,z,qp,sq,e,?_⟩
  have fr' : q = ((3*(s-t):ℕ):ℚ) / ((s+t:ℕ):ℚ) := by
    unfold q
    rw [Nat.cast_mul,Nat.cast_sub ts.le,Nat.cast_add,Nat.cast_ofNat]
  exact (height_le qp (by positivity) fr').trans (by omega)

end PairSingular.Curve
