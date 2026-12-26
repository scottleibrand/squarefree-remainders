import PairCurveParts

/-! A positive rational w > 9 on the auxiliary curve
Y²=w(w+3)(w−9) is necessarily a square. -/
namespace PairSingular.Curve

private theorem residues (n : ℕ) : n^2%3 = 0 ∨ n^2%3 = 1 := by
  rw [sq, Nat.mul_mod]
  have e : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases e with h|h|h <;> rw [h] <;> decide

private theorem obstruct {a b t k : ℕ} (ab : a*b=3*t^2)
    (eq : a^2=27*k^2+6*a*b+27*b^2) (da : 3 ∣ a) (nb : ¬3 ∣ b) : False := by
  obtain ⟨c,rfl⟩ := da
  have cb : c*b=t^2 := by nlinarith only [ab]
  have e : c^2=3*k^2+2*(c*b)+3*b^2 := by nlinarith only [eq]
  have dc : 3 ∣ c := by
    apply Nat.prime_three.dvd_of_dvd_pow (n:=2)
    have := residues t
    have := residues c
    omega
  obtain ⟨d,rfl⟩ := dc
  have dt : 3 ∣ t := Nat.prime_three.dvd_of_dvd_pow (n:=2) (by
    rw [← cb, mul_assoc]
    exact dvd_mul_right _ _)
  obtain ⟨u,rfl⟩ := dt
  have bd : d*b=3*u^2 := by nlinarith only [cb]
  have f : 3*d^2=k^2+2*(d*b)+b^2 := by nlinarith only [e]
  apply nb
  apply Nat.prime_three.dvd_of_dvd_pow (n:=2)
  have := residues b
  have := residues k
  omega

private theorem dual_gcd {a b c : ℕ} (co : a.Coprime b) (e : a=c+9*b) :
    let g := Nat.gcd (a*b) ((a+3*b)*c)
    g ∣ a ∧ g ∣ 27 := by
  let g := Nat.gcd (a*b) ((a+3*b)*c)
  have cc : c.Coprime b := (Nat.coprime_add_mul_right_left c b 9).mp (e ▸ co)
  have cf : ((a+3*b)*c).Coprime b :=
    ((Nat.coprime_add_mul_right_left _ _ _).mpr co).mul_left cc
  have gc : g.Coprime b := cf.of_dvd_left (Nat.gcd_dvd_right _ _)
  have da : g ∣ a := gc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have f : (a+3*b)*c+6*a*b+27*b^2=a^2 := by rw [e];ring
  have dd : g ∣ (a+3*b)*c+6*a*b :=
    dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right da 6) b)
  refine ⟨da,(gc.pow_right 2).dvd_of_dvd_mul_right ?_⟩
  rw [Nat.dvd_add_iff_right dd, f]
  exact dvd_pow da (by decide)

theorem dual_square {w y : ℚ} (wp : 9 < w) (ey : y^2=w*(w+3)*(w-9)) :
    IsSquare w := by
  obtain ⟨a,b,ap,bp,co,fr,_⟩ := parts (show 0 < w by linarith)
  have ba : 9*b ≤ a := by
    rw [fr,lt_div_iff₀ (by positivity)] at wp
    exact_mod_cast wp.le
  obtain ⟨c,ce⟩ := Nat.exists_eq_add_of_le ba
  rw [add_comm] at ce
  have sq : IsSquare (a*b*((a+3*b)*c)) := by
    rw [← Rat.isSquare_natCast_iff, isSquare_iff_exists_sq]
    refine ⟨y*b^2, ?_⟩
    rw [mul_pow,ey,fr,ce]
    push_cast
    field_simp
    ring
  obtain ⟨t,u,ta,ub⟩ := split (mul_pos ap bp) sq
  obtain ⟨da,dg⟩ := dual_gcd co ce
  let g := Nat.gcd (a*b) ((a+3*b)*c)
  change g ∣ 27 at dg
  change g ∣ a at da
  change a*b=g*t^2 at ta
  change (a+3*b)*c=g*u^2 at ub
  have poss : g=1 ∨ g=9 ∨ g=3 ∨ g=27 := by
    have h : ∀ j : Fin 28, j.val ∣ 27 → j.val=1 ∨ j.val=9 ∨ j.val=3 ∨ j.val=27 := by decide
    exact h ⟨g,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dg)⟩ dg
  rcases poss with h|h|h
  · exact square_of_mul (t:=t) bp fr (by rw [ta,h,one_mul])
  · exact square_of_mul (t:=3*t) bp fr (by rw [ta,h];ring)
  have da' : 3 ∣ a := dvd_trans (by rcases h with h|h <;> rw [h]; decide) da
  have nb : ¬3 ∣ b := by
    intro db
    have dd := Nat.dvd_gcd da' db
    rw [co.gcd_eq_one] at dd
    contradiction
  have f : a^2=g*u^2+6*a*b+27*b^2 := by rw [← ub,ce];ring
  exfalso
  rcases h with h|h <;> rw [h] at f ta
  · obtain ⟨m,me⟩ := (show 3 ∣ a from da')
    have du : 3 ∣ u := by
      apply Nat.prime_three.dvd_of_dvd_pow (n:=2)
      rw [me] at f
      have : 3*m^2=u^2+6*(m*b)+9*b^2 := by nlinarith only [f]
      omega
    obtain ⟨k,rfl⟩ := du
    exact obstruct (k:=k) ta (by nlinarith only [f]) ⟨m,me⟩ nb
  · exact obstruct (t:=3*t) (by rw [ta];ring) f da' nb

end PairSingular.Curve
