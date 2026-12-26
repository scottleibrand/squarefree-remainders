import TowellTail

/-! Sum a difference of reciprocals to obtain an explicit uniform
estimate, then take the limit through finite prime sets. -/
namespace TowellComparison
open TowellStatement TowellAllStatement Finset PairBound.Correlation Filter
open scoped Classical Topology
noncomputable section

variable {P H : Finset ℕ} {b N p q h t n X T U : ℕ} {F : Score}

lemma reciprocal_step {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) :
    c / (u+1)^2 ≤ c/u - c/(u+1) := by
  calc
    _ ≤ c / (u*(u+1)) := div_le_div_of_nonneg_left hc (by positivity)
      (by rw [sq];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by field_simp;ring

lemma distance (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) (tp : 0 < T) (le : T ≤ U) :
    |prediction H F U - prediction H F T| ≤ 2*H.card/(T:ℝ) - 2*H.card/(U:ℝ) := by
  induction U, le using Nat.le_induction with
  | base => simp
  | succ U hu ih =>
    have step := next_error H ok U
    have up : 0 < U := tp.trans_le hu
    rw [Nat.cast_add,Nat.cast_one] at step ⊢
    apply (abs_sub_le _ (prediction H F U) _).trans
    apply (add_le_add (step.trans (reciprocal_step (by positivity) (by positivity))) ih).trans
    exact le_of_eq (by ring)

lemma finite_bound (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) (tp : 0 < T) (le : T ≤ U) :
    |prediction H F U - prediction H F T| ≤ 2*H.card/(T:ℝ) :=
  (distance H ok tp le).trans (sub_le_self _ (by positivity))

lemma converges (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) :
    Tendsto (prediction H F) atTop (𝓝 (expectation H F)) := by
  apply CauchySeq.tendsto_limUnder
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (2*H.card:ℝ)
  obtain ⟨a,f⟩ := eventually_atTop.mp (u.eventually (gt_mem_nhds ep))
  refine ⟨a+1,fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  rcases le_total y x with h|h
  · exact (finite_bound H ok (by omega : 0 < y) h).trans_lt (f y (by omega))
  rw [abs_sub_comm]
  exact (finite_bound H ok (by omega : 0 < x) h).trans_lt (f x (by omega))

theorem uniform_tail : limits := by
  intro H F ok
  refine ⟨converges H ok,fun T tp => ?_⟩
  apply le_of_tendsto ((converges H ok).sub_const _).abs
  filter_upwards [eventually_ge_atTop T] with U le
  exact finite_bound H ok tp le

end
end TowellComparison
