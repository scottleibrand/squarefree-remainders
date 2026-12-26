import GapCost

/-! The frozen progression has more surviving terms than the error bound. -/
namespace WeightedGap
open Finset Real
noncomputable section
open scoped Classical

theorem local_main {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    1 ≤ exp (2*x) * (1-x) := by
  calc
    1 ≤ (2*x+1) * (1-x) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)

theorem exp_three (n : ℕ) : exp (n:ℝ) ≤ (3:ℝ)^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  gcongr
  exact exp_one_lt_three.le

theorem main_large {t u : ℕ} {a : ℕ → ℕ} {f : Groups} {P : Finset ℕ}
    (clean : ∀ p ∈ P, Clean t a f p)
    (mu : ∑ p ∈ P, mass a f p ≤ 5*(u:ℝ)/2) :
    1 ≤ (3:ℝ)^(5*u) * main a f P := by
  calc
    _ ≤ ∏ p ∈ P, (exp (2*mass a f p)*(1-mass a f p)) :=
      one_le_prod₀ (fun p hp => local_main (mass_nn ..) (clean p hp).2.2)
    _ = exp (2*∑ p ∈ P, mass a f p) * main a f P := by
      rw [prod_mul_distrib,main,mul_sum,exp_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (main_bounds clean).1
      apply le_trans _ (exp_three (5*u))
      rw [exp_le_exp];push_cast;linarith

theorem err_small {u : ℕ} {a : ℕ → ℕ} {f : Groups} {P : Finset ℕ}
    (mu : ∑ p ∈ P, mass a f p ≤ 5*(u:ℝ)/2) :
    err a f P ≤ (3:ℝ)^(10*u) := by
  calc
    _ ≤ ∏ p ∈ P, exp (4*mass a f p) := by
      apply prod_le_prod₀ (fun p _ => by linarith [mass_nn a f p])
      exact fun p _ => by rw [add_comm];apply add_one_le_exp
    _ = exp (4*∑ p ∈ P, mass a f p) := by rw [mul_sum,exp_sum]
    _ ≤ _ := by
      apply le_trans _ (exp_three (10*u))
      rw [exp_le_exp];push_cast;linarith

theorem two_le (x : ℝ) (hx : 3 ≤ x) {u : ℕ} (hu : 0 < u) : 2 ≤ x^u := by
  calc
    _ ≤ x^1 := by rw [pow_one];linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hu

theorem err_pay {u : ℕ} (hu : 0 < u) {a : ℕ → ℕ} {f : Groups} {P : Finset ℕ}
    (mu : ∑ p ∈ P, mass a f p ≤ 5*(u:ℝ)/2) :
    2 * (3:ℝ)^(5*u) * err a f P ≤ 4^(16*u) := by
  calc
    _ ≤ (3:ℝ)^u * 3^(5*u) * 3^(10*u) := by
      have h := err_large a f P
      have k := err_small mu
      have hb := two_le 3 le_rfl hu
      have n : 0 ≤ err a f P := by linarith
      gcongr
    _ = (3:ℝ)^(16*u) := by rw [← pow_add,← pow_add];congr 1;omega
    _ ≤ _ := by gcongr;norm_num

def gap (u : ℕ) := u^(100*u)

theorem space {u D r : ℕ} (hu : 3 ≤ u) (hD : 0 < D) (sm : D ≤ u^(18*u))
    (hr : 1+(r:ℝ) ≤ (u:ℝ)^4) :
    2 * (3:ℝ)^(5*u) * (1+(r:ℝ))^(16*u) < gap u / (D:ℝ) := by
  have h3 : 3 ≤ (u:ℝ) := by exact_mod_cast hu
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ (u:ℝ)^u * (u:ℝ)^(5*u) * ((u:ℝ)^4)^(16*u) * (u:ℝ)^(18*u) := by
      have h1 := two_le u h3 (show 0 < u by omega)
      have hd : (D:ℝ) ≤ (u:ℝ)^(18*u) := by exact_mod_cast sm
      gcongr
    _ = (u:ℝ)^(88*u) := by rw [← pow_mul,← pow_add,← pow_add,← pow_add];congr 1;omega
    _ < _ := by
      rw [gap,Nat.cast_pow]
      exact pow_lt_pow_right₀ (by linarith) (by omega)

theorem positive_count {A M E x R B C : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (mainL : 1 ≤ B * M) (errS : 2 * B * E ≤ C)
    (room : 2 * B * R < A) (bp : 0 < B)
    (sieve : |x - A*M| ≤ R + A/C*E) : 0 < x := by
  have h : -(x-A*M) ≤ R + A/C*E := (neg_le_abs _).trans sieve
  have h1 : A ≤ A*(B*M) := le_mul_of_one_le_right hA mainL
  have h2 : 2*B*(A/C*E) ≤ A := by
    calc
      _ = A/C*(2*B*E) := by ring
      _ ≤ A/C*C := mul_le_mul_of_nonneg_left errS (by positivity)
      _ = _ := div_mul_cancel₀ _ hC.ne'
  apply pos_of_mul_pos_right _ bp.le
  linarith [mul_le_mul_of_nonneg_left h bp.le]

theorem survive {u D b t z : ℕ} {a : ℕ → ℕ} {f : Groups} {P : Finset ℕ}
    (hu : 3 ≤ u) (clean : ∀ p ∈ P, Clean t a f p)
    (ready : Ready t a P D z) (sm : D ≤ u^(18*u))
    (mu : ∑ p ∈ P, mass a f p ≤ 5*(u:ℝ)/2)
    (len : 1+(lengthF f P:ℝ) ≤ (u:ℝ)^4) :
    (sift f P b (gap u) D z).Nonempty := by
  apply card_pos.mp
  apply Nat.cast_pos (α:=ℝ) |>.mp
  exact positive_count (by positivity) (by positivity)
    (main_large clean mu) (err_pay (by omega) mu) (space hu ready.1 sm len)
    (by positivity) (sieveBound b (gap u) P clean (16*u) D z ready)

/-- A run of length u^(100u) cannot be covered at this cost by a valid collection
of first-difference digits. The argument works at an arbitrary translation. -/
theorem digit_escape {u t : ℕ} {F : Groups} {P : Finset ℕ} (b : ℕ)
    (hu : 3 ≤ u) (pr : ∀ p ∈ P, p.Prime)
    (valid : ∀ p ∈ P, ∀ c ∈ F p, c.valid t p)
    (budget : Cost P F ≤ 2*(u:ℝ)^2*log u) :
    ∃ i < gap u, ∀ p ∈ P, ¬ Hits p (b+i) (F p) := by
  have clean := clean_remaining pr valid
  have ready := period_ready t (frozen F) pr
  have sm := bound_period (by omega) pr budget
  obtain ⟨i,hi⟩ := survive (b:=b) hu clean ready sm (total_mass hu clean budget)
    (total_length hu pr budget)
  obtain ⟨ai,esc⟩ := mem_filter.mp hi
  obtain ⟨rng,modu⟩ := mem_filter.mp ai
  refine ⟨i,mem_range.mp rng,?_⟩
  rintro p hp ⟨c,hc,hit⟩
  by_cases h : frozen F p < c.j
  · exact esc p hp ⟨c,mem_filter.mpr ⟨hc,h⟩,hit⟩
  obtain ⟨d,_,eq⟩ := (ready.2 p hp).2
  have div : p^c.j ∣ period (frozen F) P := by
    rw [eq];exact dvd_mul_of_dvd_right (pow_dvd_pow p (le_of_not_gt h)) _
  exact (valid p hp c hc).2.2.2 ((modu.symm.of_dvd div).trans hit)

end
end WeightedGap
