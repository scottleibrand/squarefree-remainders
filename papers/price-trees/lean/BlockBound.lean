import Budget

/-! Separation at a fixed number of samples forces a finite total
charge, with no factor for the number of sites, height or blocks. -/

namespace Ties
open Finset MeasureTheory
noncomputable section
variable {X B : Type} [DecidableEq X] [Fintype B] {m K : ℕ}

namespace Ledger
variable (Q : Ledger X B)

def record (S : Choice m → ℝ → Finset X) (t : ℝ) (z : Finset X)
    (a : Choice m) (k : Fin K) := samples S t (a,k) ∩ z

/-- b v = start of the window, x v = guaranteed charge.
Unused locations have x v = 0. -/
theorem total (S : Choice m → ℝ → Finset X)
    (legal : ∀ a t, Q.legal (S a t))
    (hf : ∀ a, Integrable (fun t => Q.cost (S a t)))
    (hc : ∀ a, ∫ t, Q.cost (S a t) = 1)
    (x b : B → ℝ) (h : ∀ v, 0 ≤ b v)
    (z : B → Finset X)
    (hz : ∀ v, 0 < x v → z v ⊆ Q.region v)
    (big : ∀ v, 0 < x v → (#(z v)+1)^K < 2^m)
    (read : ∀ v, 0 < x v → ∀ t ∈ Set.Icc (b v) (2*b v),
      Function.Injective (record (K := K) S t (z v)))
    (rate : ∀ v, 0 < x v → ∀ t ∈ Set.Icc (b v) (2*b v), ∀ i j : Sample m K,
      Cross (samples S t i ∩ Q.region v) (samples S t j ∩ Q.region v) →
      x v ≤ (Q.loss v).d ((samples S t i ∩ samples S t j) ∩ Q.region v) / 5) :
    ∑ v, b v * x v ≤ (Fintype.card (PairIndex m K) : ℝ) * 2 := by
  apply Q.budget S hf hc x b h
  intro t
  have pos (v : B) (ht : 0 < pulse (b v) (2*b v) (x v) t) :
      t ∈ Set.Icc (b v) (2*b v) ∧ 0 < x v := by
    by_cases e : t ∈ Set.Icc (b v) (2*b v)
    · exact ⟨e,by simpa [pulse,e] using ht⟩
    · simp [pulse,e] at ht
  apply Q.simultaneous (fun i : Sample m K => samples S t i) (fun i => legal _ _) z _
    (fun v hv => hz v (pos v hv).2) (fun v hv => big v (pos v hv).2)
    (fun v hv => read v (pos v hv).2 t (pos v hv).1)
  intro v hv i j hcross
  obtain ⟨ht,hx⟩ := pos v hv
  simpa only [pulse,Set.indicator_of_mem ht] using rate v hx t ht i j hcross

end Ledger
#print axioms Ledger.total
end
end Ties
