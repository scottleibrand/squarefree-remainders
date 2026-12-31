import TripleTangent
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

/-- Index n represents n+1 slots. The first slot starts at the wall,
so at nonnegative surplus the unweighted density is one. -/
def rows (d : ℕ → ℝ) (w : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 1,w)
  | n+1 =>
    let t := rows d w n
    let F := ahead (d (n+1)) t.1
    (F,fun x => ahead (d (n+1)) t.2 x + F x*w x)

structure Laws (a : ℝ) (f g : ℝ → ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  pf : ∀ x, 0 ≤ x → 0 < f x
  pg : ∀ x, 0 ≤ x → 0 ≤ g x
  shape : decreasing (tangentWeight a) f
  dec : decreasing f g

variable {a b M : ℝ} {d : ℕ → ℝ} {w : ℝ → ℝ}

theorem rowLaws (pa : 0 < a) (cw : Continuous w) (pw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (aw : AntitoneOn w (Ici 0)) {n : ℕ}
    (steps : ∀ i ≤ n, 1 ≤ a*d i) :
    Laws a (rows d w n).1 (rows d w n).2 := by
  induction n with
  | zero =>
    refine ⟨continuous_const,cw,fun _ _ => one_pos,pw,?_,?_⟩
    · intro x y hx hy
      simp only [rows,one_mul,tangentWeight]
      have py := hx.trans hy
      gcongr
    · intro x y hx hy
      simp only [rows,mul_one]
      exact aw hx (hx.trans hy) hy
  | succ n ih =>
    obtain ⟨cf,cg,pf,pg,shape,dec⟩ := ih fun i h => steps i (by omega)
    have h := steps (n+1) le_rfl
    have pd : 0 < d (n+1) := by by_contra! e;nlinarith
    have pos (x : ℝ) (hx : 0 ≤ x) : 0 < ahead (d (n+1)) (rows d w n).1 x := by
      have u : 0 < x+d (n+1) := by linarith
      rw [ahead,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le u.le]
      exact intervalIntegral.integral_pos u cf.continuousOn
        (fun z hz => (pf z hz.1.le).le) ⟨0,⟨le_rfl,u.le⟩,pf 0 le_rfl⟩
    exact ⟨aheadCont cf _,(aheadCont cg _).add ((aheadCont cf _).mul cw),pos,
      fun x hx => add_nonneg (setIntegral_nonneg measurableSet_Icc fun y hy => pg y hy.1)
        (mul_nonneg (pos x hx).le (pw x hx)),
      preserveShape pa h cf (fun x hx => (pf x hx).le) shape,
      markStep cf cg dec (fun x hx => (pf x hx).le) aw _⟩

theorem compactVisits (pa : 0 < a) (pb : 0 < b) (pm : 0 ≤ M)
    (cw : Continuous w) (pw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (aw : AntitoneOn w (Ici 0)) {n : ℕ} (steps : ∀ i ≤ n, 1 ≤ a*d i)
    (v H : ℝ) (ph : 1 ≤ H) :
    let f := (rows d w n).1
    let g := (rows d w n).2
    IntegrableOn (tilt (a+2*b) f) (Ici (0:ℝ)) →
    IntegrableOn (tilt (a+2*b) g) (Ici (0:ℝ)) →
    (∫ x in Ici (0:ℝ), tilt (a+2*b) g x) ≤ M * (∫ x in Ici (0:ℝ), tilt (a+2*b) f x) →
    (∫ x in Icc H (2*H), tilt v g x) ≤
      M*inflation a b*(∫ x in Icc H (2*H), tilt v f x) := by
  intro f g fi gi bound
  obtain ⟨cf,cg,pf,pg,shape,dec⟩ := rowLaws pa cw pw aw steps
  have c (u : ℝ) : Continuous (fun x : ℝ => exp (-(u*x))) := by fun_prop
  have p : 0 < ∫ x in Icc (0:ℝ) 1, tilt (a+2*b) f x := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_pos zero_lt_one (cf.mul (c _)).continuousOn
      (fun x hx => mul_nonneg (pf x hx.1.le).le (exp_pos _).le)
      ⟨0,⟨le_rfl,zero_le_one⟩,mul_pos (pf 0 le_rfl) (exp_pos _)⟩
  exact hardEnd pa pb pm (fun x hx => (pf x hx).le) pg shape dec fi gi p bound measurableSet_Icc
    (fun _ hx => ph.trans hx.1) (fun x => exp (-(v*x))) (fun _ _ => (exp_pos _).le)
    (cf.mul (c _)).integrableOn_Icc (cg.mul (c _)).integrableOn_Icc
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.compactVisits
