import PairStepCount
import PairTraceStep

/-! Trace fibers over the even-degree extensions. No estimate for
character sums enters the argument. -/
namespace PairStep
open Filter Finset
open scoped Classical

theorem result : estimate := by
  intro p _ hp
  obtain ⟨C, cp, ev⟩ := scale_choice hp
  refine ⟨C, cp, ?_⟩
  filter_upwards [ev, eventually_ge_atTop 1] with r hr rp
  let : Fintype (GaloisField p (2*r)) := Fintype.ofFinite _
  intro c b nz a
  have hn : 0 < 2*r := by omega
  obtain ⟨S, m, _, mp, mq, room, cap⟩ := hr
  apply cap
  refine finite_bound (b := b) (a := algebraMap (ZMod p) (GaloisField p (2*r)) a)
    nz ?_ hn mp mq room
  intro x hx
  obtain ⟨ne, eq⟩ := mem_filter.mp hx
  refine ⟨(mem_erase.mp ne).1, ?_, ?_⟩
  · rw [← GaloisField.card p _ hn.ne', Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  · rw [← eq, trace_power r rp]
    rfl

#print axioms PairStep.result
end PairStep
