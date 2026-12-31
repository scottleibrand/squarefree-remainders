import CapTerminal
namespace CapHistory.Model
open MeasureTheory Real StefGeom Set AiryClock Filter PowerGate
noncomputable section
variable (M : Model) {w : ℝ} (G : ℕ → Gate w) (T : ℝ)

def fee (i : ℕ) (t s : ℝ) := gap (G i).rate s * (G i).score (t+s)
def tick (i : ℕ) (t : ℝ) (x : State) (f : ℝ → State → ℝ) (s : ℝ) :=
  if T-t < s then 0 else fee G i t s * ∫ y, f (t+s) y ∂M.search.mark x s
def survive (e : ℕ) : ℕ → ℕ → ℝ → State → ℝ
  | 0,i,t,_ => acceptG G e i t
  | n+1,i,t,x => ∫ s in Ioi 0, M.tick G T i t x (survive e n (i+1)) s

lemma tickMeas {f : ℝ → State → ℝ} (hf : Measurable (Function.uncurry f)) (i : ℕ) :
    Measurable (fun p : (ℝ × State) × ℝ => M.tick G T i p.1.1 p.1.2 f p.2) := by
  have mg : Measurable (gap (G i).rate) := by unfold gap; fun_prop
  have ms := (G i).law.mono.measurable
  unfold tick fee
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_snd
  · exact measurable_const
  · exact Measurable.mul (by fun_prop) (M.rule.average hf)

lemma surviveMeas (e n i : ℕ) : Measurable (Function.uncurry (M.survive G T e n i)) := by
  induction n generalizing i with
  | zero => exact (acceptG_law G e i).mono.measurable.comp measurable_fst
  | succ n ih =>
    have h := M.tickMeas G T (ih (i+1)) i
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0))).measurable

lemma nnTick {f : ℝ → State → ℝ} (hf : ∀ u y, 0 ≤ f u y) (i : ℕ) (t : ℝ) (x : State) (s : ℝ) :
    0 ≤ M.tick G T i t x f s := by
  unfold tick
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (nn (G i).pos _) ((G i).law.pos _)) (integral_nonneg (hf _))

lemma nnSurv (e n i : ℕ) (t : ℝ) (x : State) : 0 ≤ M.survive G T e n i t x := by
  induction n generalizing i t x with
  | zero => exact (acceptG_law G e i).pos _
  | succ n ih => exact integral_nonneg (M.nnTick G T (ih (i+1)) i t x)

lemma pushed (x : State) (s : ℝ) {p : State → Prop} (hm : MeasurableSet {z | p z}) (h : ∀ y, p (M.step x s y)) :
    ∀ᵐ z ∂M.search.mark x s, p z := by
  exact (ae_map_iff (M.rule.st x s).aemeasurable hm).mpr
    (Eventually.of_forall h)

variable (hp : 0 < w) (hw : w ≤ 9867/10000)
include hp hw

theorem lowerPay (e n i : ℕ) (t : ℝ) (ht : t ≤ T) (x : State)
    (sync : x.2.2.1 = t) (left : x.1+n = M.horizon) :
    M.floorPay T n x * M.survive G T e n i t x ≤ runG G M.search T e n i t x := by
  induction n generalizing i t x with
  | zero =>
    rw [survive,runG,mul_comm]
    exact mul_le_mul_of_nonneg_left (M.terminal T x (sync.trans_le ht)) ((acceptG_law G _ _).pos t)
  | succ n ih =>
    have reg := (M.data hp hw).regular G T
    rw [survive,runG,← integral_const_mul]
    apply integral_mono_of_nonneg _ (reg.gapInt x t e n i ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      dsimp only [tick,PowerGate.pay]
      split
      next => exact (mul_zero _).trans_le (mul_nonneg
        (mul_nonneg (nn (G i).pos _) ((future_law G _ _ _).pos _))
        (add_nonneg (exp_pos _).le (mul_nonneg (M.search.nonneg x) (exp_pos _).le)))
      next h =>
        have ht' : t+s ≤ T := by linarith
        have hl : ∀ᵐ z ∂M.search.mark x s,
            M.floorPay T (n+1) x * M.survive G T e n (i+1) (t+s) z ≤
              runG G M.search T e n (i+1) (t+s) z := by
          have a := (M.surviveMeas G T e n (i+1)).comp (measurable_prodMk_left (x:=t+s))
          have b := ((M.data hp hw).runMeas G T e n (i+1)).comp (measurable_prodMk_left (x:=t+s))
          apply M.pushed x s (measurableSet_le (measurable_const.mul a) b)
          intro y
          rw [← M.conserved T n x s y left]
          apply ih _ _ ht'
          · exact congrArg (fun z => z+s) sync
          · change x.1+1+n = _
            omega
        unfold fee
        rw [mul_left_comm,← integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun z => mul_nonneg (M.positiveFloor ..).le (M.nnSurv ..))
          (reg.futureInt x s t e n (i+1) hs ht') hl)
          (mul_nonneg (nn (G i).pos _) ((G i).law.pos _))
    · exact Eventually.of_forall fun s => mul_nonneg (M.positiveFloor ..).le
        (M.nnTick G T (M.nnSurv G T e n (i+1)) i t x s)
end
end CapHistory.Model
