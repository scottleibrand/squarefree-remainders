import SignalRead

/-! Turning a difference between the two ways to resolve a price tie
into an injective code on whole schedules. No direction of a tie
in another buffer is prescribed in this argument. -/

namespace Ties
open Finset MeasureTheory
noncomputable section

variable {X : Type} [DecidableEq X] {J K m : ℕ} {t : ℝ}

/-- Each bit needs only a local isolated score, indexed by the bit and
the current *set* in a fixed buffer. The actual entropy row may deviate
from this score by half the error allowance. -/
structure Sensor (S : Choice m → ℝ → Finset X) (z : Finset X) (i : Fin m)
    (J K : ℕ) (t : ℝ) where
  window : PulseData J K t
  localSites : Finset X
  inside : localSites ⊆ z
  small : #localSites ≤ J
  row : Choice m → Trace window.H
  isolated : Bool → Finset X → ℝ
  approx : ∀ a, ∀ u ∈ Set.Icc window.ε window.H,
    |(row a).g u - isolated (a i) (S a u ∩ localSites)| ≤ window.δ / 2
  tie : ∀ a, ∀ u ∈ Set.Icc window.ε window.H,
    pulse window.a window.b window.η u ≤
      isolated true (S a u ∩ localSites) - isolated false (S a u ∩ localSites)

namespace Sensor
variable {S : Choice m → ℝ → Finset X} {z : Finset X} {i : Fin m}
  {A : Choice m → X → ℝ}

theorem different (stops : ∀ a, Until (S a) (A a))
    {a b : Choice m} (ia : a i = true) (ib : b i = false)
    (e : Ledger.record (K := K) S t z a = Ledger.record S t z b)
    (sensor : Sensor S z i J K t) : False := by
  let D := sensor
  have he (k : Fin K) :
      S a (clock k*t) ∩ D.localSites = S b (clock k*t) ∩ D.localSites := by
    have ee : S a (clock k*t) ∩ z = S b (clock k*t) ∩ z := congrFun e k
    simpa only [inter_assoc,inter_eq_right.mpr D.inside] using
      congrArg (fun q => q ∩ D.localSites) ee
  apply distinguish D.window (D.row a) (D.row b) D.small (stops a) (stops b) _ he
  intro u hu h
  have ha := D.approx a u hu
  have hb := D.approx b u hu
  have lo := D.tie a u hu
  rw [ia,h] at ha
  rw [ib] at hb
  rw [h] at lo
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

theorem decode (stops : ∀ a, Until (S a) (A a))
    (sensors : ∀ i, Sensor S z i J K t) :
    Function.Injective (Ledger.record (K := K) S t z) := by
  intro a b h
  funext i
  cases ha : a i <;> cases hb : b i
  · rfl
  · exact (different stops hb ha h.symm (sensors i)).elim
  · exact (different stops ha hb h (sensors i)).elim
  · rfl

end Sensor

namespace Ledger
variable {B : Type} [Fintype B] (Q : Ledger X B)

/-- A uniform weighted bound on every family of blocks with m
independently readable ties, using only the cost axes of the ledger. -/
theorem blocks (S : Choice m → ℝ → Finset X)
    (A : Choice m → X → ℝ) (stops : ∀ a, Until (S a) (A a))
    (legal : ∀ a t, Q.legal (S a t))
    (hf : ∀ a, Integrable (fun t => Q.cost (S a t)))
    (hc : ∀ a, ∫ t, Q.cost (S a t) = 1)
    (x b : B → ℝ) (h : ∀ v, 0 ≤ b v)
    (z : B → Finset X)
    (hz : ∀ v, 0 < x v → z v ⊆ Q.region v)
    (size : ∀ v, 0 < x v → #(z v) ≤ m*J)
    (big : (m*J+1)^K < 2^m)
    (read : ∀ v, 0 < x v → ∀ t ∈ Set.Icc (b v) (2*b v),
      ∀ i, Sensor S (z v) i J K t)
    (rate : ∀ v, 0 < x v → ∀ t ∈ Set.Icc (b v) (2*b v), ∀ i j : Sample m K,
      Cross (samples S t i ∩ Q.region v) (samples S t j ∩ Q.region v) →
      x v ≤ (Q.loss v).d ((samples S t i ∩ samples S t j) ∩ Q.region v) / 5) :
    ∑ v, b v * x v ≤ (Fintype.card (PairIndex m K) : ℝ) * 2 :=
  Q.total S legal hf hc x b h z hz
    (fun v hv => lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right (size v hv) 1) K) big)
    (fun v hv t ht => Sensor.decode stops (read v hv t ht)) rate

end Ledger

#print axioms Sensor.decode
#print axioms Ledger.blocks
end
end Ties
