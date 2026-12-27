import FracCut

/-! A bound independent of the number of coordinates, possible depths,
or number of tests. The assumptions for a coordinate of arity q are the
uniform probability bound q^(-a) for each depth-a test and a Mertens
upper bound for the list of arities with multiplicity. -/
namespace Protected.Fractional.System
open Finset Real Filter
open scoped Classical
noncomputable section
variable {k β : ℝ}

theorem uniform (kp : 1 < k) (km : k ≤ 3) (strict : 2^k-1 < β*(k-1)) (C : ℝ) (s : ℕ) :
    ∃ M : ℕ, ∀ T : System, T.Mertens C → T.ordered → T.mult s →
      (∀ i ∈ T.S, M ≤ T.norm i) →
      (1/2) * exp (-4 * T.weight (T.tariff β)) ≤ T.uncovered := by
  obtain ⟨A,lo,hi⟩ := exists_between strict
  have ap : 0 ≤ A := le_trans (sub_nonneg.mpr
    (one_le_rpow (by norm_num) (by linarith : 0 ≤ k))) lo.le
  have sp := sub_pos.mpr hi
  obtain ⟨Y,tar,sm,yp⟩ := ((choose_tariff lo kp.le β).and
    ((choose_high sp C A k s).and (eventually_ge_atTop 2))).exists
  obtain ⟨M,head⟩ := cutoff_size C s Y
  refine ⟨M,?_⟩
  intro T mert sort mult top
  obtain ⟨adm,sl,le⟩ := tar T
  apply T.density mult kp.le adm le
  have a := head T mert sort mult top (T.reduced β Y) (fun j hj =>
    ite_eq_left (mem_filter.mp hj).2) k
  have b : ∑ p ∈ T.high Y, T.fee s k (T.reduced β Y) p ≤ 1/32 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (T.tail_sum mert yp sp) (major_nn C A k s)).trans sm)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨r,t⟩ := mem_filter.mp hj
    exact T.bound_high mert (mem_range.mp r) kp.le km ap adm sl
      (β := β) (ite_eq_right t.not_ge) s
  have eq : T.low Y ∪ T.high Y = range T.m := by ext i;simp [low,high];omega
  have dis : Disjoint (T.low Y) (T.high Y) := disjoint_left.mpr fun _ l h =>
    (mem_filter.mp h).2.not_ge (mem_filter.mp l).2
  rw [←eq,sum_union dis]
  linarith only [a,b]

/-- The real power 2.1 suffices to replace a log-cubed weight times a
slowly growing factor by a log-to-the-2.99 weight. -/
theorem log_299 (C : ℝ) (s : ℕ) :
    ∃ M : ℕ, ∀ T : System, T.Mertens C → T.ordered → T.mult s →
      (∀ i ∈ T.S, M ≤ T.norm i) →
      (1/2) * exp (-4 * T.weight (T.tariff (299/100))) ≤ T.uncovered :=
  uniform (by norm_num) (by norm_num) below_three C s

theorem log_cube (C : ℝ) (s : ℕ) :
    ∃ M : ℕ, ∀ T : System, T.Mertens C → T.ordered → T.mult s →
      (∀ i ∈ T.S, M ≤ T.norm i) →
      (1/2) * exp (-4 * T.weight (T.tariff 3)) ≤ T.uncovered :=
  uniform (k := 21/10) (by norm_num) (by norm_num) (by linarith [below_three]) C s

#print axioms uniform
#print axioms log_299
#print axioms log_cube
end
end Protected.Fractional.System
