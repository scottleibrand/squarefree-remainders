import AiryArray

/-! Products and nested integrals for sequences of different marginal laws.
No auxiliary probability space appears in the public conclusion. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure ℝ} {μ : Measure X} {ν : Measure Y} {Z : X → ℝ}
  {l b A M h : ℝ}

theorem kernel_pullback {e : Y → X} (he : MeasurePreserving e ν μ)
    (mz : Measurable Z) (d : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    kernel ν (Z ∘ e) d f = kernel μ Z d f := by
  unfold kernel
  congr 1
  funext x
  have q : Measurable (fun t => arrival d f (x+Z t)) :=
    (arrival_meas _ mf).comp (measurable_const.add mz)
  exact change_measure he q

namespace Entry
variable {m : Model ρ X}

/-- Each step uses its own measure. The input f is the terminal payoff and
step zero acts first. -/
def evaluate (j : ℕ → Entry m l b A M) (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => kernel (j n).μ m.val ((j n).d*h^3) (evaluate j h f n)

def pairing (j : ℕ → Entry m l b A M) (h : ℝ) (n : ℕ) (I J : Region) :=
  ∫ x in I.scaled h, evaluate j h ((J.scaled h).indicator (fun _ => 1)) n x ∂ρ

def total (j : ℕ → Entry m l b A M) (n : ℕ) :=
  ∑ i ∈ Finset.range n, energy (j i).a (j i).d

def variation (j : ℕ → Entry m l b A M) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1),
    |dilation (j (i+1)).a (j (i+1)).d - dilation (j i).a (j i).d|

theorem total_eq (j : ℕ → Entry m l b A M) (n : ℕ) :
    energySum (lift j) n = total j n := by
  unfold energySum total
  simp_rw [lift_d]
  rfl

theorem variation_eq (j : ℕ → Entry m l b A M) (n : ℕ) :
    tv (lift j) n = variation j n := by
  induction n with
  | zero => simp [tv,variation]
  | succ n ih =>
    rw [tv,ih]
    cases n with
    | zero => simp [variation,AiryODE.scale]
    | succ n =>
      simp only [variation,Nat.succ_sub_one,Finset.sum_range_succ];rfl

theorem evaluate_eq (j : ℕ → Entry m l b A M) (h : ℝ) {f : ℝ → ℝ}
    (mf : Measurable f) (n : ℕ) :
    scalar (lift j) h f n = evaluate j h f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scalar,lift_d,evaluate,← ih]
    exact kernel_pullback (coord j n) m.meas _ (scalar_meas _ _ mf _)

theorem pairing_eq (j : ℕ → Entry m l b A M) (h : ℝ) (n : ℕ) (I J : Region) :
    endpoint (lift j) h n I J = pairing j h n I J := by
  unfold endpoint pairing
  rw [evaluate_eq j h (measurable_const.indicator (J.measurable h))]

variable [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

def operator (j : ℕ → Entry m l b A M) (hh : 0 < h) : ℕ → Space ρ →L[ℝ] Space ρ
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => ((j n).single.raw hh).comp (operator j hh n)

theorem raw_lift (j : ℕ → Entry m l b A M) (hh : 0 < h) (i : ℕ) :
    (lift j i).raw hh = (j i).single.raw hh := by
  apply ContinuousLinearMap.ext
  intro v
  have f : Measurable (⇑v) := (Lp.stronglyMeasurable v).measurable
  apply Lp.ext
  refine (raw_ae m.grid _ hh v f (Filter.EventuallyEq.refl _ _)).trans ?_
  have eq : kernel (joint j) (lift j i).Z ((lift j i).charge h) v =
      kernel (j i).μ (j i).single.Z ((j i).single.charge h) v :=
    kernel_pullback (coord j i) m.meas _ f
  rw [eq]
  exact (raw_ae m.grid _ hh v f (Filter.EventuallyEq.refl _ _)).symm

theorem operator_eq (j : ℕ → Entry m l b A M) (hh : 0 < h) (n : ℕ) :
    rawProduct (lift j) hh n = operator j hh n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rawProduct,operator,raw_lift,ih]

#print axioms variation_eq
#print axioms pairing_eq
#print axioms operator_eq
end Entry
end AiryODE

namespace AiryODE
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {l b A M α V τ : ℝ}

/-- No common innovation law or lattice span is among the hypotheses. -/
theorem marginal_log (m : Model ρ X) (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A)
    (hm : 0 ≤ M) (hα : 0 < α) (hv : 0 ≤ V) (I J : Region) (ht : 0 < τ) :
    ∃ C D H₀ : ℝ, 0 < C ∧ 0 < D ∧ 0 < H₀ ∧
    ∀ {H : ℝ} (hH : 0 < H) (_ : H₀ ≤ H) (j : ℕ → Entry m l b A M) (n : ℕ),
      (∀ i < n, α ≤ (j i).a) → Entry.variation j n ≤ V →
      let U := Entry.operator j (inv_pos.mpr hH) n
      let B := Entry.pairing j H⁻¹ n I J
      let e := Entry.total j n / H^2
      0 < ‖U‖ ∧ |log ‖U‖ + e| ≤ C+D*(n/H^3) ∧
      (τ*H^2 ≤ n → 0 < B ∧ |log B - log H + e| ≤ C+D*(n/H^3)) := by
  obtain ⟨C,D,N,cp,dp,np,q⟩ := airy_log (Ω := ℕ → X) hl hlb ha hm hα hv I J ht
  refine ⟨C,D,N,cp,dp,np,?_⟩
  intro H hH hN j n low var
  have e := q m.grid hH hN (Entry.lift j) n low ((Entry.variation_eq j n).trans_le var)
  simpa only [Entry.operator_eq,Entry.pairing_eq,Entry.total_eq] using e

#print axioms marginal_log
end AiryODE
