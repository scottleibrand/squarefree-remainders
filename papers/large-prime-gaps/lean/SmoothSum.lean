import SmoothCut

namespace Protected.Moment
open Finset Real Filter
noncomputable section

lemma telescope {y n : ℕ} (h : 2 ≤ n) :
    (∑ p ∈ past n \ past y, ((p:ℝ)^2)⁻¹) ≤ 1 := by
  let f := fun i : ℕ => -((i:ℝ)-1)⁻¹
  have sub : past n \ past y ⊆ Ico 2 n := by
    intro p hp
    obtain ⟨lt,pr⟩ := in_past.mp (mem_sdiff.mp hp).1
    exact mem_Ico.mpr ⟨pr.two_le,lt⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  have diff (p : ℕ) (hp : p ∈ Ico 2 n) : ((p:ℝ)^2)⁻¹ ≤ f (p+1) - f p := by
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    have pos : (0:ℝ) < p-1 := by linarith
    have pp : (0:ℝ) < p := by linarith
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
    linarith
  refine (sum_le_sum diff).trans ?_
  rw [sum_Ico_sub _ h]
  have g : (2:ℝ) ≤ n := by exact_mod_cast h
  have t : 0 ≤ ((n:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  norm_num [f]
  linarith

lemma small_fee {y q n k : ℕ} {M γ v : ℝ} (yv : 0 ≤ v) (hy : 2 ≤ y) (l : y ≤ q)
    (mn : 0 ≤ M) (small : 2 * M ≤ exp (-γ*log q))
    (up : 3 + v ≤ γ*k) (mass : (∏ p ∈ past q, cost (rate y p) k n) ≤ q) :
    fee n y k q M ≤ ((q:ℝ)^2)⁻¹ * exp (-v * log y) := by
  have py : (1:ℝ) < y := Nat.one_lt_cast.mpr hy
  have yp : (y:ℝ) ≤ q := by exact_mod_cast l
  have pq : (0:ℝ) < q := by linarith
  have g := log_pos (py.trans_le yp)
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) small k) mass
    (prod_nonneg fun _ _ => cost_nn ..) (by positivity)
  refine h.trans ?_
  rw [←exp_nat_mul, show ((q:ℝ)^2)⁻¹ = exp (-(2*log q)) by
    rw [exp_neg,two_mul,exp_add,exp_log pq,sq], ←exp_add]
  rw [show exp ((k:ℝ)*(-γ*log q)) * q = exp ((k:ℝ)*(-γ*log q) + log q)
    by rw [exp_add,exp_log pq],exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right up g.le,
    mul_le_mul_of_nonneg_left (log_le_log (by linarith : (0:ℝ) < y) yp) yv]

theorem tail_bound {γ c : ℝ} (pg : 0 < γ) (pc : 0 < c) (lt : c*log 2 < γ) :
    ∀ᶠ y : ℕ in atTop, ∀ (n H : ℕ) (d a : ℕ → ℕ) (F : Finset ℕ) (C : ℕ → ℝ),
    y ≤ n → (∀ i ∈ F, 1 < d i ∧ d i < n) → (∀ i ∈ F, d i ∣ H) →
    (∀ q ∈ past n \ past y, Allow d F q (C q) ∧ 2*C q ≤ exp (-γ*log q)) →
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD d i]) →
    (leftOver d a F y H : ℝ) ≤ H * exp (-(c*log (log y)) * log y) := by
  filter_upwards [tune pg pc lt,ll.eventually (eventually_ge_atTop 0)] with y t yy
  intro n H d a F C ge size per ok cover
  obtain ⟨hy,k,kp,u,cap⟩ := t
  refine (bound (order := fun _ => k) size per ge
    (fun q hq => ⟨(ok q hq).1,kp⟩) cover).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let v := c * log (log y)
  have nv : 0 ≤ v := mul_nonneg pc.le yy
  have qge (q) (hq : q ∈ past n \ past y) : y ≤ q ∧ q.Prime := by
    obtain ⟨r,s⟩ := mem_sdiff.mp hq
    have pr := (in_past.mp r).2
    exact ⟨le_of_not_gt (fun h => s (in_past.mpr ⟨h,pr⟩)),pr⟩
  have cmp (q) (hq : q ∈ past n \ past y) :=
    small_fee nv hy (qge q hq).1 (ok q hq).1.1 (ok q hq).2 u
      (cap q (qge q hq).1 (qge q hq).2 n)
  refine (sum_le_sum cmp).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left (exp_pos _).le (telescope (hy.trans ge))

#print axioms tail_bound
end
end Protected.Moment
