import PeriodBudgetSingle

namespace PeriodBudget

theorem result : conclusion :=
  ⟨limit_iff,fun _ rp _ => upper rp,fun _ rp _ => strict_upper rp,
    summable,large,first⟩

#print axioms result

end PeriodBudget
