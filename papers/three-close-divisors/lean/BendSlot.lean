import BendBound
namespace TripleBend
open Tangent CapHistory PowerGate Real Finset
noncomputable section

variable {v s η A L : ℝ} {l : Rates}

/-- These conditions concern the deterministic schedule only. -/
structure Fit (v s η : ℝ) : Prop where
  bottom : 1/2 ≤ v
  high : v+2*(8*η) ≤ 9867/10000
  pos : 0 < η
  nn : 0 ≤ s
  small : s ≤ 1/4
  inner : s ≤ η/2
  weak : 8*η ≤ v

lemma Fit.v1 (h : Fit v s η) : v ≤ 1 := by linarith [h.high,h.pos]
lemma Fit.vp (h : Fit v s η) : 0 < v := by linarith [h.bottom]
lemma Fit.vg (h : Fit v s η) : η < v := by linarith [h.weak,h.pos]

def Fit.tilt (h : Fit v s η) : Tilt :=
  ⟨v,8*η,h.vp,(by linarith [h.pos]),h.weak,h.high⟩

def Fit.schedule (h : Fit v s η) : Schedule := fun _ _ => h.tilt

structure Chart (v η : ℝ) (J K M : ℕ) (A L : ℝ) (l : Rates) : Prop where
  start : 0 ≤ A
  width : 0 ≤ L
  lo : 2*η ≤ l 0
  inc : Monotone l
  cap : ∀ i, l i ≤ v
  last : l J = v
  low : ∀ i, i < J → wall l A i ≤ log (count (i+1) K) - M - 1
  high : ∀ i, i < J → log (count (i+1) K) - M - 1 ≤ wall l A i+L

def overhead (B w η L A : ℝ) (N M : ℕ) :=
  tariff w M B (8*η) 0 N * tabFactor (8*η) L * secondLoss η * (1+A)

theorem slotPrice {T w : ℝ} {N : ℕ} (mid : Middle T N) (q : Slope) (fit : Fit v s η)
    (hw : 0 < w) (a : Slot N)
    (c : Chart v η (horizon q.s a.1) a.1 a.2 A L l) :
    price (rule mid q (fit.schedule N) a) T w a.2.val slack a.1.val (padded 0).1 ≤
      overhead slack w η L A N a.2 * walkPrice v l N (horizon q.s a.1) T A s η := by
  let D : Two v (8*η) := rule mid q (fit.schedule N) a
  have z : Sandwich D (wall l A) L := ⟨c.width,c.low,c.high⟩
  have k := gridBarrier c.inc fit.pos fit.v1 c.lo c.cap A
  have p (i) : 0 < l i := lt_of_lt_of_le (by linarith [fit.pos] : 0 < 2*η)
    (c.lo.trans (c.inc (Nat.zero_le i)))
  have u := priceUnmarked (D:=D) rfl z k (fit.weak.trans fit.v1) (Nat.cast_nonneg a.2.val)
    hw (k:=a.1.val) (fun _ _ => rfl) T slack (padded 0).1
  have d := bareWalk (D:=D) fit.bottom fit.v1 fit.pos fit.vg fit.nn fit.small fit.inner p
    c.start c.last
  refine u.trans (mul_le_mul ?_ d ?_ ?_)
  · change visitCharge D (wall l A) L w a.2.val slack 0 ≤ overhead slack w η L A D.N a.2
    have r := (exp_pos _).le.trans (tariffFloor hw (Nat.cast_nonneg a.2.val) slack (8*η) 0 D.N)
    have e := secondPos fit.pos
    rw [visitCharge,overhead]
    apply mul_le_mul_of_nonneg_left _ (by unfold tabFactor;positivity)
    apply add_le_add_right
    rw [wall,stepLevel,zeroLevel]
    exact max_le c.start (by linarith [one_div_pos.mpr (p 0)])
  · exact mul_nonneg (exp_pos _).le
      ((massEnv' (freeLaw fit.pos.le fit.vg D.endpoint (D.N-D.J)) (wall l A) D.J).nn 0)
  have r := (exp_pos _).le.trans (tariffFloor hw (Nat.cast_nonneg a.2.val) slack (8*η) 0 N)
  have e := secondPos fit.pos
  have an := c.start
  unfold overhead tabFactor;positivity
end
end TripleBend
#print axioms TripleBend.slotPrice
