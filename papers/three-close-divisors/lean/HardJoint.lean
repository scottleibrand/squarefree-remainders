import HardCount
namespace TripleCount.Endpoint.Sharp
open Real Filter TripleBend Finset
open scoped Classical
noncomputable section
variable {v A : ℝ}
theorem polylogUpper (h : RootRate v) (ha : 1 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      count A x ≤ D * (log (log (log x)))^5 *
        (x / (log x)^(leadingCost v) *
          exp (-airyCost v * (log (log x))^((1:ℝ)/3)) / (log (log x))^(polynomial v)) := by
  obtain ⟨C,p⟩ := tightLog h (by norm_num : (0:ℝ) ≤ 5) ha (five h)
  refine ⟨exp C,exp_pos _,?_⟩
  filter_upwards [p,valueEq v 0,logsTop.eventually (eventually_gt_atTop 0)] with x q e g
  apply q.trans_eq
  rw [zero_mul,add_zero,value,sub_zero] at e
  change _ = exp C * (log (time x))^5 * (x / (log x)^(leadingCost v) *
    exp (-airyCost v * (time x)^((1:ℝ)/3)) / (time x)^(polynomial v))
  rw [e,exp_add,exp_add]
  have j : exp (5*log (log (time x))) = (log (time x))^5 := by
    simpa only [Nat.cast_ofNat,exp_log g] using exp_nat_mul (log (log (time x))) 5
  rw [j];ring


/-- One pair of bounds for both endpoint conventions throughout any fixed
compact interval of ratios. The exponents on log T are proof losses. -/
theorem uniform {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let F := value root 0 x
      let Lx := log (log (log x))
      c * F / Lx^(20*(1-leadingCost root)) ≤ ((strict A ⌊x⌋₊).card:ℝ) ∧
      ((strict A ⌊x⌋₊).card:ℝ) ≤ count A x ∧
      count A x ≤ C * Lx^5 * F := by
  obtain ⟨c,pc,l⟩ := polylogLower rootSpec (show 1 < b+1 by linarith)
  obtain ⟨C,pC,u⟩ := polylogUpper rootSpec ha
  refine ⟨c,C,pc,pC,?_⟩
  filter_upwards [l,u] with x lb ub
  intro A h
  have k := bracket A ⌊x⌋₊
  refine ⟨lb.trans ((fewer (add_le_add_left h.2 1) x).trans ?_),
    Nat.cast_le.mpr (card_le_card k.2),(fewer h.1 x).trans ?_⟩
  · exact Nat.cast_le.mpr (card_le_card k.1)
  · simpa only [value,sub_zero,time] using ub
theorem deltaEq (x : ℝ) (ha : 0 < A) :
    ((Ioc 0 ⌊x⌋₊).filter fun n => StefPrime.delta (log A) n ≤ 2) = exceptions A ⌊x⌋₊ := by
  ext n
  rw [mem_filter,mem_Ioc,mem]
  apply and_congr_right
  intro m
  rw [hooley m.1,exp_log ha]

/-- Actual counts, without hypotheses on a random-walk comparison. -/
theorem quantitative {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let T := log (log x)
      let F := x / (log x)^(leadingCost root) * exp (-airyCost root*T^((1:ℝ)/3)) /
        T^(polynomial root)
      let R := (((Ioc 0 ⌊x⌋₊).filter fun n => StefPrime.delta (log A) n ≤ 2).card:ℝ)
      c * F / (log T)^(20*(1-leadingCost root)) ≤ R ∧ R ≤ C * (log T)^5 * F := by
  obtain ⟨c,C,pc,pC,h⟩ := uniform ha hab
  refine ⟨c,C,pc,pC,?_⟩
  filter_upwards [h] with x u
  intro A hA
  obtain ⟨l,m,r⟩ := u A hA
  have p := zero_lt_one.trans (ha.trans_le hA.1)
  simpa only [deltaEq x p,value,sub_zero,count,time] using And.intro (l.trans m) r
end
end TripleCount.Endpoint.Sharp
#print axioms TripleCount.Endpoint.Sharp.uniform
#print axioms TripleCount.Endpoint.Sharp.quantitative
