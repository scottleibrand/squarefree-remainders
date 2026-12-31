import HardTransfer
import BendLedger
namespace TripleBend.Exact
open Real Tangent CapHistory PowerGate TripleCount
noncomputable section
variable {v η s T w : ℝ}

def unitCost (v η : ℝ) := tabFactor (8*η) gap * secondLoss η * exp ((v+η)*gap)
def visits (v η m : ℝ) := unitCost v η * (2+m+gap)

lemma unitPos (v : ℝ) (e : 0 < η) : 0 < unitCost v η := by
  have := secondPos e
  unfold unitCost tabFactor
  positivity

theorem slot (h : RootRate v) {N : ℕ} (mid : Middle T N) (fit : Fit v s η)
    (hw : 0 < w) (a : Slot N) (t : 1 ≤ T) (kt : (a.1.val:ℝ) ≤ T) :
    CapHistory.price (rule mid h.slope (fit.schedule N) a) T w a.2.val
      CapHistory.slack a.1.val (padded 0).1 ≤
      tariff w a.2.val CapHistory.slack (8*η) 0 N * visits v η a.2.val *
        walkPrice v (rates v a.1) N (bendIndex v a.1) T (startHeight T a.2) s η := by
  let D : Two v (8*η) := rule mid h.slope (fit.schedule N) a
  let b := boundary v a.1 a.2
  have j : D.J = bendIndex v a.1 := cutExact v a.1
  have z : Sandwich D b gap := by
    refine ⟨gapNN,fun i hi => (compare h a.2.val ?_).1,fun i hi => (compare h a.2.val ?_).2⟩ <;>
      rwa [←j]
  have u := priceUnmarked (D:=D) rfl z (barrier h fit a.1 a.2) (fit.weak.trans fit.v1)
    (Nat.cast_nonneg a.2.val) hw (k:=a.1.val) (fun _ _ => rfl) T CapHistory.slack (padded 0).1
  let f := wall (rates v a.1) (startHeight T a.2)
  have k : rates v a.1 D.J = v := by rw [j,rateLast]
  have d := bareWalk (D:=D) fit.bottom fit.v1 fit.pos fit.vg fit.nn fit.small fit.inner
    (ratesPos h a.1) (startPos t a.2.val) k
  have r := freeLaw fit.pos.le fit.vg D.endpoint (D.N-D.J)
  have tr : unmarked D b 0 ≤ exp ((v+η)*gap)*unmarked D f 0 := by
    unfold unmarked
    rw [j]
    exact transfer h t kt a.2.val r
  have q : bareRate D b T 0 ≤ exp ((v+η)*gap)*bareRate D f T 0 := by
    rw [bareRate,bareRate,mul_left_comm (exp ((v+η)*gap))]
    exact mul_le_mul_of_nonneg_left tr (exp_pos _).le
  have nn : 0 ≤ bareRate D f T 0 :=
    mul_nonneg (exp_pos _).le ((massEnv' r f D.J).nn _)
  have tau := (exp_pos _).le.trans
    (tariffFloor hw (Nat.cast_nonneg a.2.val) CapHistory.slack (8*η) 0 N)
  have e := secondPos fit.pos
  have tick := visitChargeNN D b fit.pos (Nat.cast_nonneg a.2.val) hw gap CapHistory.slack 0
  have cost : visitCharge D b gap w a.2.val CapHistory.slack 0 * exp ((v+η)*gap) ≤
      tariff w a.2.val CapHistory.slack (8*η) 0 N * visits v η a.2.val := by
    rw [visitCharge,visits,unitCost]
    have l : 1+max 0 (0-b 0) ≤ 2+(a.2.val:ℝ)+gap := by
      unfold b
      linarith only [first h a.1.val a.2.val]
    change tariff w a.2.val CapHistory.slack (8*η) 0 N * _ * _ * _ * _ ≤ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (show 0 ≤ tariff w a.2.val CapHistory.slack (8*η) 0 N * tabFactor (8*η) gap *
        secondLoss η by unfold tabFactor;positivity)) (exp_pos _).le).trans_eq ?_
    ring
  refine u.trans ((mul_le_mul_of_nonneg_left q tick).trans ?_)
  rw [←mul_assoc]
  apply mul_le_mul cost _ nn ((mul_nonneg tick (exp_pos _).le).trans cost)
  rw [j] at d
  exact d
end
end TripleBend.Exact
#print axioms TripleBend.Exact.slot
