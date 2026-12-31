import PowerIntensity

namespace PowerBoxes
open Real MeasureTheory Finset Filter
noncomputable section

def Free (w : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, ∀ W ⊆ S, U ≠ V → U ≠ W → V ≠ W →
    w ≤ |(∑ i ∈ U, f i) - ∑ i ∈ V, f i| ∨
    w ≤ |(∑ i ∈ U, f i) - ∑ i ∈ W, f i| ∨
    w ≤ |(∑ i ∈ V, f i) - ∑ i ∈ W, f i|

def valid (w : ℝ) (a b : ℕ → ℝ) (S : Finset ℕ) :=
  ∀ f : ℕ → ℝ, (∀ i ∈ S, f i ∈ Set.Ioc (a i) (b i)) → Free w S f

def boxes (w L : ℝ) (P : Finset ℕ) (a b : ℕ → ℝ) (F : Family) : Prop :=
  (∀ i ∈ P, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L) ∧
  (∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j) ∧
  (∀ S ∈ F, S ⊆ P ∧ valid w a b S)

theorem restrict {w : ℝ} {a b : ℕ → ℝ} {S R : Finset ℕ}
    (hs : valid w a b S) (h : R ⊆ S) (ab : ∀ i ∈ S, a i < b i) :
    valid w a b R := by
  intro f hf U hu V hv W hw
  let g := fun i => if i ∈ R then f i else b i
  have hg : ∀ i ∈ S, g i ∈ Set.Ioc (a i) (b i) := by
    intro i hi
    unfold g
    split
    · exact hf i (by assumption)
    · exact ⟨ab i hi,le_rfl⟩
  have e (I : Finset ℕ) (hi : I ⊆ R) : ∑ i ∈ I, g i = ∑ i ∈ I, f i :=
    sum_congr rfl fun i z => ite_eq_left (hi z)
  have z := hs g hg U (hu.trans h) V (hv.trans h) W (hw.trans h)
  rw [e U hu,e V hv,e W hw] at z
  exact z

/-- single S is the event of exactly one point in each listed interval and
no other points anywhere. A collision or a point outside P is not decoded.
The atom formula is the probabilistic input. -/
structure Decode {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (w t L : ℝ) (P : Finset ℕ) (a b : ℕ → ℝ) where
  single : Finset ℕ → Set Ω
  measurable : ∀ S ⊆ P, MeasurableSet (single S)
  unique : ∀ S R, S ≠ R → Disjoint (single S) (single R)
  atom : ∀ S ⊆ P, μ.real (single S) = exp (-(log L-log t)) *
    ∏ i ∈ S, (mass t L (b i) - mass t L (a i))
  witness : ∀ S ⊆ P, ∀ x ∈ single S, ∃ f : ℕ → ℝ,
    (∀ i ∈ S, f i ∈ Set.Ioc (a i) (b i)) ∧ (Free w S f → x ∈ E)

theorem uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : Set Ω} {w t L : ℝ} {P : Finset ℕ} {a b : ℕ → ℝ} {F : Family}
    (ht : 1 ≤ t) (hl : t ≤ L) (fam : boxes w L P a b F)
    (law : Decode μ E w t L P a b) :
    total F (fun i => (b i-a i)/b i) ≤ L * exp (3/2) * μ.real E := by
  classical
  let G := P.powerset.filter (valid w a b)
  have sub : ∀ S ∈ G, S ⊆ P := fun S h => mem_powerset.mp (mem_filter.mp h).1
  have down : ∀ S ∈ F, ∀ R ⊆ S, R ∈ G := by
    intro S hs R hr
    obtain ⟨k,u⟩ := fam.2.2 S hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (hr.trans k),restrict u hr
      (fun i hi => (fam.1 i (k hi)).2.1)⟩
  apply (compare ht hl F G P a b fam.1 fam.2.1 sub down).trans
  have pl := ht.trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have inc : (⋃ S ∈ G, law.single S) ⊆ E := by
    intro x hx
    obtain ⟨S,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨f,hf,z⟩ := law.witness S (sub S hs) x hx
    exact z ((mem_filter.mp hs).2 f hf)
  apply le_trans _ (measureReal_mono inc)
  rw [measureReal_biUnion_finset (fun i _ j _ h => law.unique i j h)
    (fun i hi => law.measurable i (sub i hi))]
  unfold total
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i hi => (law.atom i (sub i hi)).symm)

/-- A single event at each N works simultaneously for all box families.
The choice of underlying measurable space may depend on N. -/
def ClockBound (cost s : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (E : Set Ω) (t : ℝ),
      IsFiniteMeasure μ ∧ 1 ≤ t ∧ t ≤ 2*log N ∧ μ.real E ≤ exp (-cost N+ε*s N) ∧
      ∀ P a b F, boxes w (2*log N) P a b F →
        Nonempty (Decode μ E w t (2*log N) P a b)

def Upper (cost s : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ P a b F, boxes w (2*log N) P a b F →
      (∑ S ∈ F, ∏ i ∈ S, (b i-a i)/b i) ≤ log N * exp (-cost N + ε*s N)

theorem upper {cost s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (h : ClockBound cost s) : Upper cost s := by
  intro w hw ε he
  filter_upwards [h w hw (ε/2) (half_pos he),
    hs.eventually (eventually_ge_atTop ((log 2+3/2)/(ε/2)))] with N hn big
  obtain ⟨Ω,m,μ,E,t,hμ,ht,hl,pe,dec⟩ := hn
  intro P a b F fam
  obtain ⟨law⟩ := dec P a b F fam
  apply (uniform ht hl fam law).trans
  have pl : 0 ≤ log N := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left pe (by positivity))
  have step : log 2 + 3/2 + (-cost N+ε/2*s N) ≤ -cost N+ε*s N := by
    linarith [(div_le_iff₀ (half_pos he)).mp big]
  have r := exp_le_exp.mpr step
  rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2)] at r
  convert mul_le_mul_of_nonneg_left r pl using 1; ring

end
end PowerBoxes
#print axioms PowerBoxes.uniform
#print axioms PowerBoxes.upper
