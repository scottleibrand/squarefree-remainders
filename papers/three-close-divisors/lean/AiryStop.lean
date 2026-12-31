import AiryPrefix
namespace AiryClock
open MeasureTheory Real Set
noncomputable section

/-- A measure on surviving successor states. Killed marks contribute zero. -/
structure Search (σ : Type*) [MeasurableSpace σ] where
  A : σ → ℝ
  B : σ → ℝ
  nonneg : ∀ x, 0 ≤ B x
  mark : σ → ℝ → Measure σ

variable {σ : Type*} [MeasurableSpace σ] (P : Search σ) (v T : ℝ)
def value (x : σ) := P.A x + P.B x

def permits : List ℝ → ℝ → Prop
  | [], _ => True
  | a::_, u => a ≤ u

open scoped Classical in
def cash (t : ℝ) (bs : List ℝ) (x : σ) (f : ℝ → σ → ℝ) (s : ℝ) :=
  if T-t < s then
    gap v s * after v bs t s * (P.A x+P.B x*exp (-3*(T-t)))
  else if permits bs (t+s) then
    gap v s * ∫ y, f (t+s) y ∂P.mark x s
  else 0

def run : ℕ → ℝ → List ℝ → σ → ℝ
  | 0,t,bs,x => accept v bs t * value P x
  | n+1,t,bs,x =>
    ∫ s in Ioi 0, cash P v T t bs x (fun u => run n u bs.tail) s

/-- Analytic assumptions for the particular measurable marked search.
The jump inequality is for an ordinary, unconditioned mark. -/
structure Regular : Prop where
  localMean : ∀ x s, 0 < s →
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/v)
  markInt : ∀ x s, 0 < s → Integrable (value P) (P.mark x s)
  futureInt : ∀ x s t n bs, 0 < s → t+s ≤ T →
    Integrable (run P v T n (t+s) bs) (P.mark x s)
  gapInt : ∀ x t n bs, t ≤ T →
    IntegrableOn (cash P v T t bs x (fun u => run P v T n u bs.tail)) (Ioi 0)

theorem stopped (hv : 0 < v) (reg : Regular P v T)
    (n : ℕ) (t : ℝ) (ht : t ≤ T) (bs : List ℝ) (x : σ) :
    run P v T n t bs x ≤ accept v bs t * value P x := by
  induction n generalizing x t bs with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    conv_rhs => rw [← total hv, value]
    refine oneStep hv (sub_nonneg.mpr ht) (after_law hv bs t) _ _ (P.nonneg x) _
      (reg.gapInt x t n bs ht) ?_ ?_
    · intro s hs
      simp only [cash,ite_eq_left hs,le_refl]
    · intro s hs h
      have ht' : t+s ≤ T := by linarith
      unfold cash
      rw [ite_eq_right (not_lt.mpr h)]
      split
      next ok =>
        have eq : after v bs t s = accept v bs.tail (t+s) := by
          cases bs with
          | nil => rfl
          | cons a bs =>
            have e : a ≤ t+s := ok
            simp [after,e]
        rw [eq,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (nn hv s)
        have bnd := integral_mono (reg.futureInt x s t n bs.tail hs ht')
          ((reg.markInt x s hs).const_mul (accept v bs.tail (t+s)))
          (fun y => ih _ ht' bs.tail y)
        rw [integral_const_mul] at bnd
        exact bnd.trans (mul_le_mul_of_nonneg_left (reg.localMean x s hs)
          ((accept_law hv bs.tail).pos _))
      next no =>
        have eq : after v bs t s = 0 := by
          cases bs with
          | nil => exact False.elim (no trivial)
          | cons a bs =>
            have e : ¬a ≤ t+s := no
            simp [after,e]
        simp [eq]

theorem restart (hv : 0 < v) (reg : Regular P v T)
    (n : ℕ) (t : ℝ) (ht : t ≤ T) (bs : List ℝ) (x : σ) :
    run P v T n t bs x / accept v bs t ≤ value P x := by
  rw [div_le_iff₀ (positive hv bs t),mul_comm (value P x)]
  exact stopped P v T hv reg n t ht bs x
end
end AiryClock
#print axioms AiryClock.stopped
#print axioms AiryClock.restart

namespace AiryClock
open MeasureTheory Real
variable {σ : Type*} [MeasurableSpace σ]

/-- Invoke the capped geometry at a fixed elapsed time, with the current
inverse-length factor A and the decayed moment coefficient B. -/
theorem fromCap (P : Search σ) (v : ℝ) (x : σ) (s R U V H Q N : ℝ)
    (ha : 0 ≤ P.A x)
    (hb : P.B x * exp (-3*s) = P.A x * (63/50*V))
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hit : 3/4*(U-V) ≤ H)
    (hr : R ≤ 1148/1000) (hd : 596/1000 ≤ 3/v+1-3*R)
    (chord : Q ≤ 1+15/16*(R-1)*U-H)
    (spread : N ≤ R*(3*V+2/5*U))
    (mark : (∫ y, value P y ∂P.mark x s) ≤ P.A x*(Q+63/50*N)) :
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/v) := by
  have h := TripleCap.drift _ _ _ _ _ _ _ hu hv hit hr hd chord spread
  rw [hb]
  apply mark.trans
  linarith only [mul_le_mul_of_nonneg_left h ha]
end AiryClock
#print axioms AiryClock.fromCap
