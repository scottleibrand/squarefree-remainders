import LinkScale

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

open Price
variable {β : ℝ}

/-- An adversary can pick a different reduced class in every block. -/
def onePerBlock (β : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop, ∃ c : ℕ, c.Coprime 36 ∧
    ((hits c L).card:ℝ) ≤ K*Price.size L β

theorem localize (h : 28/43 < β) : globalCount failure β ↔ onePerBlock β := by
  rw [Price.global_iff (by linarith : 0 < β)]
  constructor
  · rintro ⟨K,kp,f⟩
    refine ⟨K,kp,?_⟩
    filter_upwards [f] with L ok
    refine ⟨1,by decide,le_trans ?_ ok⟩
    exact_mod_cast card_le_card (show hits 1 L ⊆ (Ioc (2^L) (2^(L+1))).filter failure from
      fun _ v => mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.2.2⟩)
  rintro ⟨K,kp,f⟩
  obtain ⟨C,cp,g⟩ := blocks h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (f.and g)
  refine ⟨(2304*K+C)/((2:ℝ)^6)^β,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+6)] with L ll
  obtain ⟨i,rfl⟩ : ∃ i, L = i+6 := ⟨L-6,by omega⟩
  obtain ⟨⟨c,hc,b⟩,a⟩ := hN i (by omega)
  rw [step_six,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (a c hc).trans (by linarith)

theorem fixed (hc : c.Coprime 36) (h : 28/43 < β) :
    globalCount failure β ↔ globalCount (Fibre.target Squarefree c) β := by
  refine ⟨fun f => Fibre.restrict_to f _ _,?_⟩
  rintro ⟨K,kp,b⟩
  apply (localize h).mpr
  refine ⟨K*(2:ℝ)^β,by positivity,Eventually.of_forall fun L => ⟨c,hc,?_⟩⟩
  have e := b (2^(L+1)) (by positivity) (hits c L)
    (fun _ u => (mem_Ioc.mp (mem_filter.mp u).1).2) (fun _ u => (mem_filter.mp u).2)
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  change _ ≤ K*Price.size (L+1) β at e
  rwa [size_succ,← mul_assoc] at e

theorem same (hc : c.Coprime 36) (lo : 28/43 ≤ β) :
    Fibre.exponent failure β ↔ Fibre.exponent (Fibre.target Squarefree c) β :=
  forall_congr' fun _ => forall_congr' fun h => fixed hc (lo.trans_lt h)

#print axioms comparison
#print axioms blocks
#print axioms localize
#print axioms fixed
#print axioms same

end
end PairBound.Law.Link
