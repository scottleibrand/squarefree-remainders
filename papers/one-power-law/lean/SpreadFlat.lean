import SpreadPeak

/-! A uniform, summable high-convolution bound. The numerical length
of the convolution is deliberately left unexpanded. -/
namespace Spread
open Finset Real
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Finset (Sq p)} {f : Sq p → ℝ}
  {t r : ℝ} {L : ℕ}

theorem iterate (h : Regular H f) (gt : 1 < size H) (rp : 4 ≤ r)
    (budget : (r^2)^loss ≤ Real.sqrt (size H)) (j : ℕ) (x : Sq p) :
    walk f (4^j) x ≤ ceiling (size H) p ∨ walk f (4^j) x ≤ 1/r^j := by
  have one : 1 ≤ r := by linarith
  have pos : 0 < r := by linarith
  induction j generalizing x with
  | zero =>
    right
    rw [pow_zero,walk_one,pow_zero,div_one]
    exact (fibre_cap h.prob h.cap x).trans (one_div_le_one_div_of_le (by norm_num) gt.le
      |>.trans_eq (div_one _))
  | succ j ih =>
    rw [pow_succ (4:ℕ) j,walk_four]
    have a := h.walk (by positivity : 0 < 4^j)
    rcases step a gt rp budget x with small|⟨y,le⟩
    · exact .inl (quad_bound a.prob small x)
    rcases ih y with done|bd
    · exact .inl (le.trans ((div_le_self (a.prob.pos y) one).trans done))
    right
    rw [pow_succ r j,← div_div]
    exact le.trans (div_le_div_of_nonneg_right bd pos.le)

lemma tune (lb : loss ≤ L) (gt : (4:ℝ)^(4*L) ≤ t) :
    1 < t ∧ ∃ r : ℝ, 4 ≤ r ∧ (r^2)^loss ≤ Real.sqrt t ∧ 1/r^(4*L*3) ≤ Real.sqrt t/t^3 := by
  have lp := loss_ge.trans lb
  have pos : 0 < 4*L := by omega
  have tp := lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1:ℝ) < 4) pos.ne') gt
  have hi : 0 < t := by linarith
  let r := t^(((4*L:ℕ):ℝ)⁻¹)
  have eq : r^(4*L) = t := rpow_inv_natCast_pow hi.le pos.ne'
  have rp : 4 ≤ r := le_of_not_gt fun low =>
    (pow_lt_pow_left₀ low (by unfold r;positivity) pos.ne').not_ge (gt.trans_eq eq.symm)
  have one : 1 ≤ r := by linarith
  refine ⟨tp,r,rp,?_,?_⟩
  · apply (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul,← pow_mul]
    exact (pow_le_pow_right₀ one (by omega : 2*loss*2 ≤ 4*L)).trans_eq eq
  rw [pow_mul,eq]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr tp.le) (by positivity)

theorem flatten_at (lb : loss ≤ L) (h : Regular H f)
    (gt : (4:ℝ)^(4*L) ≤ size H) (x : Sq p) :
    walk f (4^(4*L*3)) x ≤ ceiling (size H) p := by
  obtain ⟨big,r,rp,bd,hi⟩ := tune lb gt
  rcases iterate h big rp bd (4*L*3) x with a|a
  · exact a
  exact a.trans (hi.trans (le_add_of_nonneg_right (by positivity)))

theorem flatten :
    ∃ (m : ℕ) (T : ℝ), 0 < m ∧ 0 < T ∧
      ∀ (p : ℕ) [Fact p.Prime] (H : Finset (Sq p)) (f : Sq p → ℝ),
        Regular H f → T ≤ size H → ∀ x : Sq p, walk f m x ≤ ceiling (size H) p := by
  suffices ∀ L : ℕ, loss ≤ L → ∃ (m : ℕ) (T : ℝ), 0 < m ∧ 0 < T ∧
      ∀ (p : ℕ) [Fact p.Prime] (H : Finset (Sq p)) (f : Sq p → ℝ),
        Regular H f → T ≤ size H → ∀ x : Sq p, walk f m x ≤ ceiling (size H) p from
    this loss le_rfl
  intro L lb
  exact ⟨4^(4*L*3),4^(4*L),by positivity,by positivity,fun _ _ _ _ h t => flatten_at lb h t⟩

end
end Spread
