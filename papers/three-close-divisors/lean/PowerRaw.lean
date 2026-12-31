import PowerStop
import Mathlib.Tactic.LinearCombination

namespace PowerGate
open Real MeasureTheory AiryClock
noncomputable section
variable {w v : ℝ} {G : ℕ → Gate w}

/-- One soft mark per index. Arbitrary nondecreasing hard factors can
include the exact cap barrier. An absent soft mark has surcharge zero. -/
structure Plan (v : ℝ) (G : ℕ → Gate w) where
  pos : 0 < v
  center : ℕ → ℝ
  hard : ℕ → ℝ → ℝ
  hardLaw : ∀ i, Likelihood (hard i)
  falling : ∀ i, (G (i+1)).rate ≤ (G i).rate
  score : ∀ i x, (G i).score x = hard i x *
    soft ((G i).rate-(G (i+1)).rate) (center i) x

namespace Plan
variable (D : Plan v G)
def original (i : ℕ) (t s : ℝ) := gap v s * D.hard i (t+s) *
    exp (-((G i).rate-(G (i+1)).rate)*|t+s-D.center i|)

def cost : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 1
  | n+1,i,t => cost n (i+1) 0 * (v/(G i).rate) *
    exp (((G i).rate-(G (i+1)).rate)*D.center i-((G i).rate-v)*t)

theorem nnCost (m i : ℕ) (t : ℝ) : 0 ≤ D.cost m i t := by
  induction m generalizing i t with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost]
    exact mul_nonneg (mul_nonneg (ih _ _) (div_nonneg D.pos.le (G i).pos.le)) (exp_pos _).le

theorem move (m i : ℕ) (t : ℝ) (endRate : (G (i+m)).rate = v) :
    D.cost m i t = D.cost m i 0 * exp (-((G i).rate-v)*t) := by
  cases m with
  | zero => rw [Nat.add_zero] at endRate; simp [cost,endRate]
  | succ m =>
    rw [cost,cost, mul_assoc _ (exp _),← exp_add]
    ring_nf

theorem one (m i : ℕ) (t s : ℝ) (endRate : (G (i+1+m)).rate = v) :
    D.original i t s * D.cost m (i+1) (t+s) =
    D.cost (m+1) i t * (gap (G i).rate s * (G i).score (t+s)) := by
  rw [D.move m (i+1) (t+s) endRate,cost,D.score]
  unfold original soft gap
  let a := (G i).rate
  let b := (G (i+1)).rate
  have hh : -v*s + -(a-b)*|t+s-D.center i| + -(b-v)*(t+s) =
      ((a-b)*D.center i-(a-v)*t) + -a*s + (a-b)*(t+s-D.center i-|t+s-D.center i|) := by ring
  have eq := congrArg exp hh
  simp only [exp_add] at eq
  have ha := (G i).pos.ne'
  dsimp [a,b] at eq
  have cancel := div_mul_cancel₀ v ha
  have collect (x y z r : ℝ) : x * (v/(G i).rate) * y * ((G i).rate*z*r) =
      (v/(G i).rate * (G i).rate) * (x*y*z*r) := by ring
  rw [collect,cancel]
  linear_combination D.hard i (t+s) * D.cost m (i+1) 0 * v * eq

def norm : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 1
  | n+1,i,t => ∫ s in Set.Ioi 0, D.original i t s * norm n (i+1) (t+s)

theorem normal (m i : ℕ) (t : ℝ) (e : (G (i+m)).rate = v) :
    D.norm m i t = D.cost m i t * acceptG G m i t := by
  induction m generalizing i t with
  | zero => simp [norm,cost,acceptG]
  | succ m ih =>
    have h : (G (i+1+m)).rate = v := by rw [show i+1+m = i+(m+1) by omega]; exact e
    rw [norm,acceptG,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only
    rw [ih _ _ h,← mul_assoc,D.one m i t s h]
    ring

variable {σ : Type*} [MeasurableSpace σ] (P : Search σ) (T : ℝ)

def run (extra : ℕ) : ℕ → ℕ → ℝ → σ → ℝ
  | 0,i,t,x => D.norm extra i t * value P x
  | n+1,i,t,x => ∫ s in Set.Ioi 0, D.original i t s *
      (if T-t < s then D.norm (extra+n) (i+1) (t+s) * (P.A x+P.B x*exp (-3*(T-t)))
       else ∫ y, run extra n (i+1) (t+s) y ∂P.mark x s)

theorem exactRun (extra n i : ℕ) (t : ℝ) (x : σ)
    (e : (G (i+(extra+n))).rate = v) :
    D.run P T extra n i t x =
    D.cost (extra+n) i t * runG G P T extra n i t x := by
  induction n generalizing i t x with
  | zero =>
    rw [Nat.add_zero] at *
    rw [run,runG,D.normal _ i t e,mul_assoc]
  | succ n ih =>
    have h : (G (i+1+(extra+n))).rate = v := by
      rw [show i+1+(extra+n) = i+(extra+(n+1)) by omega]; exact e
    rw [run,runG,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only [pay,future]
    rw [Nat.add_succ]
    split
    · rw [D.normal _ _ _ h,← mul_assoc,← mul_assoc,D.one _ i t s h]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, mul_assoc]
    · simp_rw [ih (i+1) (t+s) _ h]
      rw [integral_const_mul,← mul_assoc,D.one _ i t s h]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, mul_assoc]

theorem originalStopped (reg : Assumptions G P T) (extra n i : ℕ) (t : ℝ) (ht : t ≤ T)
    (x : σ) (e : (G (i+(extra+n))).rate = v) :
    D.run P T extra n i t x ≤ D.norm (extra+n) i t * value P x := by
  rw [D.exactRun P T _ _ _ _ _ e,D.normal _ i t e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (stoppedG G P T reg extra n i t ht x) (D.nnCost ..)
end Plan
end
end PowerGate
#print axioms PowerGate.Plan.normal
#print axioms PowerGate.Plan.exactRun
#print axioms PowerGate.Plan.originalStopped
