import BufferScreen

/-! The bias modulo nine supplies a low target for a sufficiently long
finite sieve. That same target bounds both ends of the range. -/
namespace Buffer
open Finset PowerStatement JointStatement Representation BufferStatement Real Filter
open scoped Classical
noncomputable section
variable {h r n B b T k : ℕ} {η δ : ℝ}

lemma low_target (r : ℕ) :
    ∃ a : ℕ, Odd a ∧ relative r a * (8/π^2) = 8/π^2 - gap r := by
  by_cases ev : Even r
  · refine ⟨3,by decide,?_⟩
    rw [relative,div_pow,ev.neg_one_pow,gap,ite_eq_left ev,ite_eq_left (by decide)]
    ring
  · have od : Odd r := Nat.not_even_iff_odd.mp ev
    refine ⟨1,by decide,?_⟩
    rw [relative,div_pow,od.neg_one_pow,gap,ite_eq_right ev,ite_eq_right (by decide)]
    ring

lemma target (rp : 0 < r) (dp : 0 < δ) :
    ∃ B b T : ℕ, Odd b ∧ cycle B T ∧
      model B T r b ≤ 8/π^2 - gap r + δ := by
  obtain ⟨a,odd,a_eq⟩ := low_target r
  obtain ⟨B,le,near⟩ := class_mean (relative r a) 3 dp
  obtain ⟨b,bo,_,low⟩ := (normalized_band le odd period_six (common_cycle B) r).1
  rw [three_ratio rp] at low
  refine ⟨B,b,_,bo,common_cycle B,low.trans ?_⟩
  linarith only [a_eq,(abs_lt.mp near).2]

lemma scale (lt : r < h) (cap : (r:ℝ)^2 ≤ δ*h)
    (ok : bound B b h r k n) :
    0 < D k n ∧ fraction k n ≤ total h r (safe B b)/(h:ℝ)^r + δ := by
  obtain ⟨a,c,u,up⟩ := ok
  have hp : 0 < h := by omega
  have dp : 0 < r.factorial * D k n :=
    (pow_pos (by omega : 0 < h-r) r).trans_le a
  have trim : (h:ℝ)^r - ↑(r.factorial * D k n) ≤ δ*(h:ℝ)^r := by
    refine (sub_le_sub_left (by exact_mod_cast a : (↑(h-r:ℕ):ℝ)^r ≤ _) _).trans
      (cutoff_cost hp ?_)
    rw [Nat.cast_sub lt.le,sub_sub_cancel]
    rwa [← sq]
  have loss := PowerCounts.denominator (by positivity : 0 < (h:ℝ)^r)
    (by exact_mod_cast dp : (0:ℝ) < ↑(r.factorial * D k n))
    (by exact_mod_cast c) (by positivity : (0:ℝ) ≤ ↑(r.factorial * U k n))
    (by exact_mod_cast Nat.mul_le_mul_left r.factorial u) trim
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)] at loss
  have le := div_le_div_of_nonneg_right up (show 0 ≤ (h:ℝ)^r by positivity)
  refine ⟨Nat.pos_of_mul_pos_left dp,?_⟩
  unfold fraction
  linarith only [le,(abs_le.mp loss).1]

theorem common (rp : 0 < r) (sm : η < gap r) :
    ∃ B b N : ℕ, Odd b ∧ r+1 < N ∧ ∀ h ≥ N, ∀ k n : ℕ,
      bound B b h r k n → 0 < D k n ∧ fraction k n + η < 8/π^2 := by
  let δ := (gap r - η) / 4
  have dp : 0 < δ := by unfold δ;linarith
  obtain ⟨B,b,T,bo,cy,low⟩ := target rp dp
  have freq : ∀ᶠ h : ℕ in atTop, ∀ x : ℕ, |total h r (safe B x) -
      model B T r x*(h:ℝ)^r| ≤ δ*(h:ℝ)^r := by
    cases r with
    | zero => omega
    | succ m => exact PlusRow.periods cy dp m
  obtain ⟨j,hj⟩ := exists_nat_gt ((r:ℝ)^2/δ)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp freq
  refine ⟨B,b,J+j+r+2,bo,by omega,?_⟩
  intro h big k n ok
  have cap : (r:ℝ)^2 ≤ δ*h := by
    rw [mul_comm δ,← div_le_iff₀ dp]
    exact hj.le.trans (by exact_mod_cast show j ≤ h by omega)
  obtain ⟨p,le⟩ := scale (by omega) cap ok
  have hp : 0 < h := by omega
  have m : total h r (safe B b)/(h:ℝ)^r ≤ model B T r b + δ := by
    rw [div_le_iff₀ (by positivity),add_mul]
    linarith only [(abs_le.mp (hJ h (by omega) b)).2]
  refine ⟨p,?_⟩
  unfold δ at *
  linarith only [m,le,low,sm]

#print axioms common
end
end Buffer
