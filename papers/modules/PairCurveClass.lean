import PairCurveParts

/-! Coprime coordinates on Y²=X(X²+3X+9). Either X is square, or
the numerator times denominator is 3t², and the accompanying form
A²+3AB+9B² is 27s². -/
namespace PairSingular.Curve

theorem norm_square {x y : ℚ} {a b : ℕ} (bp : 0 < b) (fr : x = a/(b:ℚ))
    (ey : y^2=x*(x^2+3*x+9)) : IsSquare (a*b*(a^2+3*a*b+9*b^2)) := by
  rw [← Rat.isSquare_natCast_iff,isSquare_iff_exists_sq]
  refine ⟨y*b^2, ?_⟩
  rw [mul_pow,ey,fr]
  push_cast
  field_simp

private theorem class_gcd {a b : ℕ} (co : a.Coprime b) :
    let g := Nat.gcd (a*b) (a^2+3*a*b+9*b^2)
    g ∣ a ∧ g ∣ 9 := by
  let g := Nat.gcd (a*b) (a^2+3*a*b+9*b^2)
  have cf : (a^2+3*a*b+9*b^2).Coprime b := by
    rw [show 9*b^2=9*b*b by ring, Nat.coprime_add_mul_right_left, Nat.coprime_add_mul_right_left]
    exact co.pow_left _
  have gc : g.Coprime b := cf.of_dvd_left (Nat.gcd_dvd_right _ _)
  have da : g ∣ a := gc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have dd : g ∣ a^2+3*a*b :=
    dvd_add (dvd_pow da (by decide)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right da 3) b)
  refine ⟨da,(gc.pow_right 2).dvd_of_dvd_mul_right ?_⟩
  rw [Nat.dvd_add_iff_right dd]
  exact Nat.gcd_dvd_right _ _

theorem classify {x y : ℚ} {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (co : a.Coprime b)
    (fr : x = a/(b:ℚ)) (ey : y^2=x*(x^2+3*x+9)) :
    IsSquare x ∨ ∃ t s : ℕ, a*b=3*t^2 ∧ a^2+3*a*b+9*b^2=27*s^2 := by
  obtain ⟨t,u,ta,ub⟩ := split (mul_pos ap bp) (norm_square bp fr ey)
  obtain ⟨da,dg⟩ := class_gcd co
  let g := Nat.gcd (a*b) (a^2+3*a*b+9*b^2)
  change g ∣ 9 at dg
  change g ∣ a at da
  change a*b=g*t^2 at ta
  change a^2+3*a*b+9*b^2=g*u^2 at ub
  have poss : g=1 ∨ g=9 ∨ g=3 := by
    have h : ∀ j : Fin 10, j.val ∣ 9 → j.val=1 ∨ j.val=9 ∨ j.val=3 := by decide
    exact h ⟨g,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dg)⟩ dg
  rcases poss with h|h|h
  · exact Or.inl (square_of_mul (t:=t) bp fr (by rw [ta,h,one_mul]))
  · exact Or.inl (square_of_mul (t:=3*t) bp fr (by rw [ta,h];ring))
  rw [h] at ub ta da
  have du : 3 ∣ u := by
    obtain ⟨m,me⟩ := da
    apply Nat.prime_three.dvd_of_dvd_pow (n:=2)
    rw [me] at ub
    have : 3*m^2+3*(m*b)+3*b^2=u^2 := by nlinarith only [ub]
    omega
  obtain ⟨s,rfl⟩ := du
  exact Or.inr ⟨t,s,ta,by rw [ub];ring⟩

theorem sizes {a b s t : ℕ} (ap : 0 < a) (bp : 0 < b) (ne : a ≠ 3*b)
    (ta : a*b=3*t^2) (sb : a^2+3*a*b+9*b^2=27*s^2) :
    0 < t ∧ t < s ∧ s ≤ max a b := by
  have tp : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    rw [this] at ta
    exact (mul_pos ap bp).ne' (by simpa using ta)
  have ts : t < s := by
    have e : 9*(a*b) < a^2+3*a*b+9*b^2 := by
      have p : (a:ℤ) ≠ 3*b := by exact_mod_cast ne
      have d := sq_pos_of_ne_zero (sub_ne_zero.mpr p)
      zify
      nlinarith only [d]
    rw [sb,ta] at e
    by_contra! ge
    nlinarith only [e,Nat.pow_le_pow_left ge 2]
  have sm : s ≤ max a b := by
    by_contra! h
    obtain ⟨u,v⟩ := max_lt_iff.mp h
    nlinarith only [sb,Nat.pow_le_pow_left u.le 2, Nat.pow_le_pow_left v.le 2,
      Nat.mul_le_mul u.le v.le, Nat.pow_pos (lt_trans tp ts) (n:=2)]
  exact ⟨tp,ts,sm⟩

end PairSingular.Curve
