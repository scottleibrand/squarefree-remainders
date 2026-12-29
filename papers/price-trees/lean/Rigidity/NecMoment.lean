import Rigidity.NecDual
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}


private theorem nec_harmonic_Ioc {u v : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) :
    (∑ m ∈ Ioc u v, (1:ℝ)/m) ≤ log (v:ℝ)-log (u:ℝ) := by
  induction v, hv using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hp : (0:ℝ) < v := by exact_mod_cast hu.trans h
    have hq : 0 < (v:ℝ)+1 := by positivity
    have hl := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at hl
    have he : (v:ℝ) / (v + 1) - 1 = - (1/(v+1:ℝ)) := by field_simp; ring
    rw [he] at hl
    rw [sum_Ioc_succ_top h,Nat.cast_add,Nat.cast_one]
    linarith

theorem nec_harmonic_window {l h : ℝ} (hl : 0 ≤ l) (hh : l ≤ h)
    {S : Finset ℕ} (hs : ∀ m ∈ S, exp l < m ∧ (m:ℝ) ≤ exp h) :
    (∑ m ∈ S, (1:ℝ)/m) ≤ 1+(h-l) := by
  let u := ⌊exp l⌋₊
  let v := ⌊exp h⌋₊
  have h1 : 1 ≤ u := Nat.le_floor (by simpa using one_le_exp hl)
  have huv : u ≤ v := Nat.floor_mono (exp_le_exp.mpr hh)
  have hsub : S ⊆ Ioc u v := fun m hm =>
    mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr (hs m hm).1,Nat.le_floor (hs m hm).2⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) ?_
  apply (nec_harmonic_Ioc h1 huv).trans
  have hv : log v ≤ h := (log_le_iff_le_exp (by exact_mod_cast h1.trans huv)).mpr (Nat.floor_le (exp_pos _).le)
  have hu : (1:ℝ) ≤ u := by exact_mod_cast h1
  have he : l ≤ 1+log u := by
    apply exp_le_exp.mp; rw [exp_add,exp_log (by linarith : (0:ℝ) < u)]
    have he1 : exp l < (u:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [exp_one_gt_d9]
  linarith

theorem nec_harmonic_all {D : ℝ} (hD : 1 ≤ D) :
    (∑ m ∈ ambient D, (1:ℝ)/m) ≤ 1 + log D := by
  have hm : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using hD)
  have hh := nec_harmonic_Ioc le_rfl hm
  have h : ambient D = insert 1 (Ioc 1 ⌊D⌋₊) := by
    ext; simp only [ambient,mem_Icc,mem_insert,mem_Ioc]; omega
  have hp : (0:ℝ) < ⌊D⌋₊ := by exact_mod_cast hm
  rw [h,sum_insert (by simp)]
  simp only [log_one,Nat.cast_one,div_one] at hh ⊢
  linarith [log_le_log hp (Nat.floor_le (zero_le_one.trans hD))]

private theorem nec_bernoulli_mgf {N u : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hu : 0 < u) (hu' : u ≤ 1/2) :
    (∑ A ∈ (ambient (exp N)).powerset,
      atomWeight (ambient (exp N)) A * exp (u * (A.filter P).card)) ≤
    exp ((u+2*u^2) * ∑ i ∈ (ambient (exp N)).filter P, (1:ℝ)/i) := by
  simp_rw [mul_comm u (Nat.cast _),exp_nat_mul]
  rw [atomWeight_filter_pgf,mul_sum,exp_sum]
  have he := one_le_exp hu.le
  have hu1 : exp u - 1 ≤ u + 2*u^2 := by
    have h := exp_bound_div_one_sub_of_interval hu.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < 1-u)] at h
    apply le_of_mul_le_mul_right _ (show 0 < 1-u by linarith)
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
  apply prod_le_prod₀
  · intro i _; exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg _))
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm 1,mul_one_div]
  gcongr

/-- A lower bound on the mass of a record forces every one of its
deterministic minimum counts to respect the harmonic clock. -/
theorem nec_count_limit {N u L M : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hu : 0 < u) (hu' : u ≤ 1/2) (hn : 2 ≤ u*N) (hl : L ≤ N)
    (hmean : (∑ i ∈ (ambient (exp N)).filter P, (1:ℝ)/i) ≤ 1 + L)
    {Ω : Finset (Finset ℕ)} (hs : Ω ⊆ (ambient (exp N)).powerset)
    (hm : exp (-(u^2*N)) ≤ ∑ A ∈ Ω, atomWeight (ambient (exp N)) A)
    (h : ∀ A ∈ Ω, M ≤ (A.filter P).card) :
    M ≤ L + 4*u*N := by
  have he : exp (-(u^2*N)+u*M) ≤ exp ((u+2*u^2)*(1+L)) := by
    rw [exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right hm (exp_pos _).le) ?_
    rw [sum_mul]
    have hle := (nec_bernoulli_mgf (N:=N) P hu hu').trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by positivity)))
    refine le_trans ?_ hle
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun A _ _ =>
      mul_nonneg (atomWeight_nonneg _ _) (exp_pos _).le))
    exact sum_le_sum fun A ha => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h A ha) hu.le)) (atomWeight_nonneg _ _)
  rw [exp_le_exp] at he
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg u),
    mul_le_mul_of_nonneg_left hn hu.le,mul_le_mul_of_nonneg_left hu' hu.le]


theorem nec_small_success {N : ℝ} (hn : 256 ≤ N) (E : Finset ℕ → Prop)
    (he : 3/4 ≤ logProb (exp N) E) :
    1/2 ≤ ∑ A ∈ (ambient (exp N)).powerset.filter
      (fun A => E A ∧ (A.card:ℝ) ≤ 2*N),atomWeight (ambient (exp N)) A := by
  let S := ambient (exp N)
  let G := S.powerset.filter (fun A => E A ∧ (A.card:ℝ) ≤ 2*N)
  let B := S.powerset.filter (fun A => 2*N < (A.card:ℝ))
  have hb : ∑ A ∈ B, atomWeight S A ≤ 1/4 := by
    by_contra! h
    have hu : exp (-((1/8:ℝ)^2*N)) ≤ 1/4 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((1/8:ℝ)^2*N)])
    have he' := nec_harmonic_all (one_le_exp (show 0 ≤ N by linarith))
    rw [log_exp] at he'
    have hle := nec_count_limit (N:=N) (L:=N) (M:=2*N) (u:=1/8)
      (fun _ => True) (by norm_num) (by norm_num) (by linarith) le_rfl
      (by simpa using he') (show B ⊆ _ from filter_subset _ _) (hu.trans h.le)
      (fun A ha => by simpa using (mem_filter.mp ha).2.le)
    linarith
  have h : logProb (exp N) E ≤ ∑ A ∈ G, atomWeight S A + ∑ A ∈ B, atomWeight S A := by
    unfold logProb G B S
    rw [sum_filter,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have hp := atomWeight_nonneg (exp N) A
    by_cases h : (A.card:ℝ) ≤ 2*N
    · simp [h,not_lt_of_ge h]
    simp [h,lt_of_not_ge h]; split <;> simp [hp]
  change 1/2 ≤ ∑ A ∈ G,atomWeight S A
  linarith

theorem nec_pigeon {I J : Type} [Fintype J] [Nonempty J] (s : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (P : I → J → Prop) [∀ j, DecidablePred (fun i => P i j)] (h : ∀ i ∈ s, ∃ j, P i j) :
    ∃ j, (∑ i ∈ s, w i) ≤ (Fintype.card J:ℝ) * ∑ i ∈ s.filter (fun i => P i j), w i := by
  let f j := ∑ i ∈ s.filter (fun i => P i j), w i
  obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
  have ha : ∑ i ∈ s,w i ≤ ∑ j,f j := by
    unfold f
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨q,hq⟩ := h i hi
    apply le_trans _ (single_le_sum (f:=fun j => if P i j then w i else 0)
      (fun _ _ => by split <;> simp [hw i hi]) (mem_univ q))
    simp [hq]
  exact ⟨j, ha.trans ((sum_le_sum hj).trans (by simp [f]))⟩
end
end Rigidity
