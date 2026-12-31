import HardJoint
namespace TripleCount
open Real Filter Finset Endpoint
open scoped Classical
noncomputable section

/-- A single interval for the two integer conventions and the Hooley
count. The positive constants and the starting cutoff may depend on
the compact ratio interval. -/
theorem threeDivisorRemainder {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let n := ⌊x⌋₊
      let R := (((Ioc 0 n).filter fun m => ∀ d e f : ℕ, d ∣ m → e ∣ m → f ∣ m →
        d < e → e < f → A * d ≤ f).card : ℝ)
      let S := ((strict A n).card : ℝ)
      let D := (((Ioc 0 n).filter fun m => StefPrime.delta (log A) m ≤ 2).card : ℝ)
      let T := log (log x)
      let F := x / (log x)^(leadingCost root) * exp (-airyCost root*T^((1:ℝ)/3)) /
        T^(polynomial root)
      D = R ∧ c * F / (log T)^(20*(1-leadingCost root)) ≤ S ∧ S ≤ R ∧
        R ≤ C * (log T)^5 * F := by
  obtain ⟨c,C,pc,pC,good⟩ := Endpoint.Sharp.uniform ha hab
  refine ⟨c,C,pc,pC,?_⟩
  filter_upwards [good] with x bound
  intro A h
  have eq := Endpoint.Sharp.deltaEq x (zero_lt_one.trans (ha.trans_le h.1))
  refine ⟨congrArg (fun s : Finset ℕ => (s.card : ℝ)) eq,?_⟩
  have z := bound A h
  simp only [value,sub_zero,time] at z
  exact z

/-- The power inferred from the exact count has error O(log L / L)
uniformly on compact intervals. Here L = log log log x. -/
theorem measuredError {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ D : ℝ, ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let Lx := log (log (log x));
      -(5*log Lx + D)/Lx ≤ measuredPower root A x - polynomial root ∧
      measuredPower root A x - polynomial root ≤ (20*(1-leadingCost root)*log Lx + D)/Lx := by
  obtain ⟨C,up⟩ := Endpoint.Sharp.tightLog rootSpec
    (by norm_num : (0:ℝ) ≤ 5) ha (Endpoint.Sharp.five rootSpec)
  obtain ⟨c,lo⟩ := fineLower rootSpec (ha.trans_le hab)
  refine ⟨max C c,?_⟩
  filter_upwards [up,lo,eventually_ge_atTop (1:ℝ),
    logsTop.eventually (eventually_gt_atTop 0)] with x u l x1 p
  intro A h
  have k : 0 < Endpoint.count A x := nonempty x1
  have us := (log_le_iff_le_exp k).mpr ((fewer h.1 x).trans u)
  have ls := (le_log_iff_exp_le k).mpr (l.trans (fewer h.2 x))
  unfold target fee at us ls
  dsimp only [measuredPower]
  change -(5*log (log (time x)) + max C c)/log (time x) ≤ _ ∧
    _ ≤ (20*(1-leadingCost root)*log (log (time x)) + max C c)/log (time x)
  rw [le_sub_iff_add_le,div_add' _ _ _ p.ne',div_le_div_iff_of_pos_right p,sub_le_iff_le_add,
    div_add' _ _ _ p.ne',div_le_div_iff_of_pos_right p]
  constructor <;> linarith only [us,ls,le_max_left C c,le_max_right C c]

end
end TripleCount
#print axioms TripleCount.threeDivisorRemainder
#print axioms TripleCount.measuredError
