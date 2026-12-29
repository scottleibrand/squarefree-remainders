import Decode
import Levels

/-! Local data are only required at a finite set of selected roots.
The unused coefficient locations in the ledger are kept in the proof. -/

namespace Ties
open Finset MeasureTheory
noncomputable section

structure Trials (V : Finset Word) (m : ℕ) where
  Q : Ledger Word ↥V
  S : Choice m → ℝ → Finset Word
  A : Choice m → Word → ℝ
  stops : ∀ a, Until (S a) (A a)
  legal : ∀ a t, Q.legal (S a t)
  area : ∀ a, Integrable (fun t => Q.cost (S a t))
  unit : ∀ a, ∫ t, Q.cost (S a t) = 1

variable {V W : Finset Word} {m J K : ℕ}

/-- An experiment with m bits at a single block. -/
structure Observation (P : Trials V m) (v : ↥V) (J K : ℕ) where
  start : ℝ
  charge : ℝ
  nn : 0 ≤ start
  sites : Finset Word
  inside : sites ⊆ P.Q.region v
  count : #sites ≤ m * J
  events : ∀ t ∈ Set.Icc start (2*start), ∀ i, Sensor P.S sites i J K t
  pay : ∀ t ∈ Set.Icc start (2*start), ∀ i j : Sample m K,
    Cross (samples P.S t i ∩ P.Q.region v) (samples P.S t j ∩ P.Q.region v) →
    charge ≤ (P.Q.loss v).d ((samples P.S t i ∩ samples P.S t j) ∩ P.Q.region v) / 5

theorem selected (P : Trials V m) (sub : W ⊆ V)
    (ok : (m*J+1)^K < 2^m)
    (bill : Word → ℝ)
    (obs : ∀ v : ↥V, v.val ∈ W → Observation P v J K)
    (scale : ∀ (v : ↥V) (e : v.val ∈ W),
       bill v.val ≤ (obs v e).start * (obs v e).charge) :
    ∑ w ∈ W, bill w ≤ (Fintype.card (PairIndex m K) : ℝ) * 2 := by
  let b := fun v : ↥V => if e : v.val ∈ W then (obs v e).start else 0
  let x := fun v : ↥V => if e : v.val ∈ W then (obs v e).charge else 0
  let z := fun v : ↥V => if e : v.val ∈ W then (obs v e).sites else ∅
  have nn (v) : 0 ≤ b v := by
    unfold b
    split
    · exact (obs _ _).nn
    · exact le_rfl
  have active (v) (h : 0 < x v) : v.val ∈ W := by
    by_contra e
    simp [x,e] at h
  have lower : ∑ w ∈ W, bill w ≤ ∑ v, b v * x v := by
    calc
      _ = ∑ v : ↥V, if v.val ∈ W then bill v.val else 0 := by
        have e := sum_finset_coe (fun w => if w ∈ W then bill w else 0) V
        apply Eq.trans _ e.symm
        rw [← sum_filter]
        congr 1
        ext w
        simp only [mem_filter]
        exact ⟨fun h => ⟨sub h,h⟩,fun h => h.2⟩
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        by_cases hv : v.val ∈ W
        · simpa [b,x,hv] using scale v hv
        · simp [b,x,hv]
  apply lower.trans
  apply P.Q.blocks P.S P.A P.stops P.legal P.area P.unit x b nn z _ _ ok
  · intro v hv t ht i
    have e := active v hv
    simp only [b,z,dite_eq_left e] at ht ⊢
    exact (obs v e).events t ht i
  · intro v hv t ht
    have e := active v hv
    simp only [b,x,dite_eq_left e] at ht ⊢
    exact (obs v e).pay t ht
  · intro v hv
    have e := active v hv
    simpa [z,e] using (obs v e).inside
  · intro v hv
    have e := active v hv
    simpa [z,e] using (obs v e).count

#print axioms selected
end
end Ties
