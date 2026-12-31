import PowerRaw
namespace PowerGate
open AiryClock Real
noncomputable section
/-- N terminal gaps, J early hard constraints. The optional second
penalty is at gap j (numbered from one), disabled by j=0. -/
structure Two (v δ : ℝ) where
  hv : 0 < v
  hd : 0 ≤ δ
  N : ℕ
  J : ℕ
  j : ℕ
  early : J < N
  mark : j ≤ J
  wall : ℕ → ℝ
  endpoint : ℝ
namespace Two
variable {v δ : ℝ} (D : Two v δ)
def rate (i : ℕ) := v + (if i < D.N then δ else 0) + (if i < D.j then δ else 0)
def center (i : ℕ) := if i+1 = D.N then D.endpoint else D.wall (i+1)
def hard (i : ℕ) (x : ℝ) := if i < D.J then (if D.wall (i+1) ≤ x then (1:ℝ) else 0) else 1
theorem hardLaw (i : ℕ) : Likelihood (D.hard i) := by
  have one : Likelihood (fun _ => (1:ℝ)) :=
    ⟨fun _ _ _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
  unfold hard
  by_cases h : i < D.J
  · simp only [h,ite_true]
    exact gate one _
  · simp only [h,ite_false]
    exact one

theorem drop (i : ℕ) :
    D.rate i-D.rate (i+1) = if i+1 = D.N ∨ i+1 = D.j then δ else 0 := by
  have hj := D.mark
  have hn := D.early
  unfold rate
  split_ifs <;> first | omega | ring

theorem falling (i : ℕ) : D.rate (i+1) ≤ D.rate i := by
  rw [← sub_nonneg,D.drop]
  split; exacts [D.hd,le_refl _]

def gates (i : ℕ) : Gate (v+2*δ) where
  rate := D.rate i
  pos := by unfold rate; split_ifs <;> linarith [D.hv,D.hd]
  le := by unfold rate; split_ifs <;> linarith [D.hd]
  score := fun x => D.hard i x * soft (D.rate i-D.rate (i+1)) (D.center i) x
  law := both (D.hardLaw i) (soft_law (sub_nonneg.mpr (D.falling i)) _)

def plan : Plan v D.gates where
  pos := D.hv
  hard := D.hard
  center := D.center
  hardLaw := D.hardLaw
  falling := D.falling
  score := fun _ _ => rfl

theorem raw (i : ℕ) (t s : ℝ) :
    D.plan.original i t s = gap v s * D.hard i (t+s) *
      exp (-(if i+1 = D.N ∨ i+1 = D.j then δ else 0)*|t+s-D.center i|) := by
  simp only [Plan.original,plan,gates,D.drop]

theorem restart {σ : Type*} [MeasurableSpace σ] (P : Search σ) (T : ℝ)
    (reg : Assumptions D.gates P T) (extra n i : ℕ) (t : ℝ) (ht : t ≤ T)
    (x : σ) (count : i+(extra+n) = D.N) :
    D.plan.run P T extra n i t x ≤ D.plan.norm (extra+n) i t * value P x := by
  apply D.plan.originalStopped P T reg extra n i t ht x
  have e := D.mark.trans D.early.le
  simp [count,gates,rate,not_lt.mpr e]
end Two
end
end PowerGate
#print axioms PowerGate.Two.raw
#print axioms PowerGate.Two.restart
