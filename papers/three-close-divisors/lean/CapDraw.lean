import CapHistory
namespace CapHistory
open MeasureTheory Real StefGeom TripleCap Set AiryClock
noncomputable section
def record (x : State) (y : ℝ) : State := (x.1+1,push y x.2.1,x.2.2)
def clock (x : State) (s : ℝ) := exp (x.2.2.1+s)
def amp (x : State) := exp x.2.2.2
lemma recordM : Measurable (fun p : State × ℝ => record p.1 p.2) := by
  have m : Measurable (fun p : State × ℝ => push p.2 p.1.2.1) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | zero => exact measurable_snd
    | succ i => exact (measurable_pi_apply i).comp measurable_fst.snd.fst
  exact (measurable_fst.fst.add_const 1).prodMk (m.prodMk measurable_fst.snd.snd)

lemma dnn {t y : ℝ} (ht : 0 < t) (hy : y ∈ Icc (-t) t) : 0 ≤ density t y := by
  unfold density
  have x := (div_le_iff₀ ht).mpr (show y ≤ 1*t by linarith [hy.2])
  have z := (le_div_iff₀ ht).mpr (show -1*t ≤ y by linarith [hy.1])
  exact mul_nonneg (by positivity) (by nlinarith)

namespace Model
variable (M : Model)
def remaining (x : State) := M.horizon-(x.1+1)
def rel (x : State) (y : ℝ) := capRatio (M.Z x) (M.remaining x) M.K y
def step (x : State) (s y : ℝ) : State :=
  (x.1+1,push y x.2.1,x.2.2.1+s,x.2.2.2+(log 3-log (M.rel x y))/8)
def zone (x : State) (s : ℝ) := Icc (-(clock x s)) (clock x s)
def allowed (x : State) (s : ℝ) := {y | x.1 < M.horizon ∧ y ∈ zone x s ∧ y ∉ M.Z x M.K}
def weight (x : State) (s : ℝ) := (M.allowed x s).indicator (density (clock x s))

lemma update (x : State) (s y : ℝ) :
    M.Z (M.step x s y) = advance (M.Z x) y := by rfl

lemma recordEq (x : State) (y : ℝ) : child (M.Z x) y = widths (M.Z (record x y)) := by
  funext k
  change length (advance (M.Z x) y k) = length (M.build (x.1+1) (push y x.2.1) k)
  rw [build]; rfl

def val (n : ℕ) (x : State) := complete (widths (M.Z x)) n M.K

lemma valM' (n : ℕ) : Measurable (M.val n) := completeMeas _ M.widthM n M.K

lemma relEq (x : State) (y : ℝ) : M.rel x y =
    3 * M.val (M.remaining x) (record x y) / M.val (M.remaining x+1) x := by
  unfold rel capRatio val
  rw [M.recordEq]

lemma relM : Measurable (fun p : State × ℝ => M.rel p.1 p.2) := by
  have a : Measurable (fun p : ℕ × State => M.val p.1 p.2) :=
    measurable_from_prod_countable_right M.valM'
  have m : Measurable (fun p : State × ℝ => M.remaining p.1) :=
    (measurable_of_countable (f:=fun i : ℕ => M.horizon-(i+1))).comp measurable_fst.fst
  simp_rw [M.relEq]
  exact (measurable_const.mul (a.comp (m.prodMk recordM))).div
    (a.comp ((m.add_const 1).prodMk measurable_fst))

lemma stepM : Measurable (fun p : (State × ℝ) × ℝ => M.step p.1.1 p.1.2 p.2) := by
  have pair : Measurable (fun p : (State × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have rm := recordM.comp pair
  have r := M.relM.comp pair
  exact rm.fst.prodMk (rm.snd.fst.prodMk ((measurable_fst.fst.snd.snd.fst.add
    measurable_fst.snd).prodMk (measurable_fst.fst.snd.snd.snd.add
      ((measurable_const.sub r.log).div_const 8))))

lemma weightM : Measurable (fun p : (State × ℝ) × ℝ => M.weight p.1.1 p.1.2 p.2) := by
  have mc : Measurable (fun p : (State × ℝ) × ℝ => clock p.1.1 p.1.2) :=
    (measurable_fst.fst.snd.snd.fst.add measurable_fst.snd).exp
  have m : MeasurableSet {p : (State × ℝ) × ℝ | p.2 ∈ M.allowed p.1.1 p.1.2} :=
    (measurableSet_lt measurable_fst.fst.fst measurable_const).inter
      (((measurableSet_le mc.neg measurable_snd).inter (measurableSet_le measurable_snd mc)).inter
        (((M.graph M.K).preimage (measurable_fst.fst.prodMk measurable_snd)).compl))
  have md : Measurable (fun p : (State × ℝ) × ℝ => density (clock p.1.1 p.1.2) p.2) := by
    unfold density clock; fun_prop
  exact md.indicator m

def rule : Draw.Rule State where
  weight := M.weight
  step := M.step
  mw := M.weightM
  ms := M.stepM
  nn := by
    intro x s y
    by_cases h : y ∈ M.allowed x s
    · rw [weight,indicator_of_mem h]; exact dnn (exp_pos _) h.2.1
    · rw [weight,indicator_of_notMem h]

def search : Search State where
  A := amp
  B := fun x => amp x*(63/50*(moment (M.Z x M.K)/(exp x.2.2.1)^3))
  nonneg := fun x => mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num)
    (div_nonneg (integral_nonneg fun y => sq_nonneg y) (by positivity)))
  mark := M.rule.kernel

lemma aM : Measurable M.search.A := measurable_snd.snd.snd.exp
lemma bM : Measurable M.search.B :=
  M.aM.mul (measurable_const.mul ((M.momentM M.K).div (measurable_snd.snd.fst.exp.pow_const 3)))
lemma valM : Measurable (value M.search) := M.aM.add M.bM
lemma ampStep (x : State) (s y : ℝ) :
    amp (M.step x s y) = amp x * gain (M.rel x y) := by exact exp_add _ _
lemma decay (x : State) (s : ℝ) : M.search.B x * exp (-3*s) =
    M.search.A x * (63/50*(moment (M.Z x M.K)/(clock x s)^3)) := by
  simp only [search,clock,exp_add, mul_pow,← exp_nat_mul]
  rw [show -3*s = -((3:ℕ):ℝ)*s by norm_num,neg_mul,exp_neg]
  ring
end Model
end
end CapHistory
