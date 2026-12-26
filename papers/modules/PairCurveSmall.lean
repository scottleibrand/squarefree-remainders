import PairCurveClass

/-! Kernel reduction of the small-height endpoint. Checking all
fractions through 25 avoids a separate reducedness condition. -/
namespace PairSingular.Curve

private def good (a b : ℕ) : Bool :=
  let p := a*b*(a^2+3*a*b+9*b^2)
  p.sqrt^2 != p || a == 3*b || a == 0 || b == 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem check : ∀ i j : Fin 26, good i j = true := by decide +kernel

theorem small {x y : ℚ} (xp : 0 < x) (ey : y^2=x*(x^2+3*x+9))
    (le : height x ≤ 25) : x = 3 := by
  obtain ⟨a,b,ap,bp,_,fr,h⟩ := parts xp
  obtain ⟨r,e⟩ := norm_square bp fr ey
  have ha : a < 26 := by omega
  have hb : b < 26 := by omega
  have c : good a b = true := check ⟨a,ha⟩ ⟨b,hb⟩
  dsimp only [good] at c
  rw [e,Nat.sqrt_eq,sq] at c
  simp [ap.ne',bp.ne'] at c
  rw [fr,c]
  push_cast
  field_simp

#print axioms small
end PairSingular.Curve
