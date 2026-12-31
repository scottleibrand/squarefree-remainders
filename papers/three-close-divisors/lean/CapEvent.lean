import CapSurvival
namespace CapHistory.Model
open MeasureTheory Real StefGeom Set AiryClock Filter PowerGate
noncomputable section
variable (M : Model) {w : ℝ} (G : ℕ → Gate w) (T : ℝ)

lemma subprob (x : State) (s : ℝ) {f : State → ℝ} (hf : Measurable f)
    (h : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    Integrable f (M.search.mark x s) ∧ (∫ y, f y ∂M.search.mark x s) ≤ 1 := by
  have j : IntegrableOn (density (clock x s)) (zone x s) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  have ij := (integrable_indicator_iff (show MeasurableSet (zone x s) from measurableSet_Icc)).mpr j
  let f' := fun y => M.weight x s y * f (M.step x s y)
  have n (y) : 0 ≤ f' y := mul_nonneg (M.rule.nn ..) (h _).1
  have b (y) : f' y ≤ (zone x s).indicator (density (clock x s)) y := by
    apply (mul_le_of_le_one_right (M.rule.nn x s y) (h (M.step x s y)).2).trans
    change M.weight x s y ≤ _
    unfold weight
    by_cases a : y ∈ M.allowed x s
    · rw [indicator_of_mem a,indicator_of_mem a.2.1]
    rw [indicator_of_notMem a]
    by_cases u : y ∈ zone x s
    · rw [indicator_of_mem u]; exact dnn (exp_pos _) u
    · rw [indicator_of_notMem u]
  have it : Integrable f' := ij.mono'
    ((M.rule.wt x s).mul (hf.comp (M.rule.st x s))).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_of_nonneg (n y)).trans_le (b y))
  refine ⟨(M.rule.integ x s hf).mpr it,?_⟩
  change (∫ y, f y ∂M.rule.kernel x s) ≤ _
  rw [M.rule.eval x s hf]
  apply (integral_mono it ij b).trans
  rw [integral_indicator (show MeasurableSet (zone x s) from measurableSet_Icc)]
  exact (full (show 0 < clock x s from exp_pos _)).le

lemma tickBound (e n i : ℕ) (t : ℝ) (x : State)
    (h : ∀ u y, M.survive G T e n (i+1) u y ≤ 1) :
    IntegrableOn (M.tick G T i t x (M.survive G T e n (i+1))) (Ioi 0) ∧
    M.survive G T e (n+1) i t x ≤ 1 := by
  let F := M.tick G T i t x (M.survive G T e n (i+1))
  have bound (s) : F s ≤ gap (G i).rate s := by
    unfold F tick
    split
    · exact nn (G i).pos _
    have m : Measurable (M.survive G T e n (i+1) (t+s)) :=
      (M.surviveMeas G T e n (i+1)).comp measurable_prodMk_left
    have a := M.subprob x s m (fun y => ⟨M.nnSurv ..,h _ y⟩)
    exact (mul_le_of_le_one_right (mul_nonneg (nn (G i).pos _) ((G i).law.pos _)) a.2).trans
      (mul_le_of_le_one_right (nn (G i).pos _) ((G i).law.bound _))
  have hi : IntegrableOn F (Ioi 0) := (integ (G i).pos 0).mono'
    (((M.tickMeas G T (M.surviveMeas G T e n (i+1)) i).comp
      (measurable_prodMk_left (x:=(t,x)))).aestronglyMeasurable)
    (Eventually.of_forall fun s => (norm_of_nonneg
      (M.nnTick G T (M.nnSurv G T e n (i+1)) i t x s)).trans_le (bound s))
  exact ⟨hi,(integral_mono hi (integ (G i).pos 0) bound).trans_eq (gap_mass (G i).pos)⟩

theorem atMostOne (e n i : ℕ) (t : ℝ) (x : State) : M.survive G T e n i t x ≤ 1 := by
  induction n generalizing i t x with
  | zero => exact (acceptG_law G _ _).bound _
  | succ n ih => exact (M.tickBound G T e n i t x (ih _)).2

variable {v : ℝ} (D : Plan v G)
def originalEvent (e : ℕ) : ℕ → ℕ → ℝ → State → ℝ
  | 0,i,t,_ => D.norm e i t
  | n+1,i,t,x => ∫ s in Ioi 0, if T-t < s then 0 else
      D.original i t s * ∫ y, originalEvent e n (i+1) (t+s) y ∂M.search.mark x s

theorem originalEq (e n i : ℕ) (t : ℝ) (x : State) (last : (G (i+(e+n))).rate = v) :
    M.originalEvent G T D e n i t x = D.cost (e+n) i t * M.survive G T e n i t x := by
  induction n generalizing i t x with
  | zero => exact D.normal e i t last
  | succ n ih =>
    have l : (G (i+1+(e+n))).rate = v := by
      rw [show i+1+(e+n)=i+(e+(n+1)) by omega];exact last
    rw [originalEvent,survive,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only [tick,fee]
    split
    · simp
    · simp_rw [ih _ _ _ l]
      rw [integral_const_mul,← mul_assoc,D.one _ i t s l]
      simp only [Nat.add_assoc,mul_assoc]

theorem eventBound (hp : 0 < w) (hw : w ≤ 9867/10000)
    (e n i : ℕ) (t : ℝ) (ht : t ≤ T) (x : State)
    (sync : x.2.2.1 = t) (left : x.1+n = M.horizon)
    (last : (G (i+(e+n))).rate = v) :
    M.floorPay T n x * M.originalEvent G T D e n i t x ≤ D.norm (e+n) i t * value M.search x := by
  rw [M.originalEq G T D e n i t x last,D.normal _ i t last,mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.nnCost ..)
  exact (M.lowerPay G T hp hw e n i t ht x sync left).trans
    (stoppedG G M.search T ((M.data hp hw).regular G T) e n i t ht x)
end
end CapHistory.Model
#print axioms CapHistory.Model.subprob
#print axioms CapHistory.Model.atMostOne
#print axioms CapHistory.Model.eventBound
