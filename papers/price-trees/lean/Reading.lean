import Arrangement

/-! Converting the same two entropy estimates into a sensor at any
sampling scale in the required interval. -/
namespace Ties
open Finset
noncomputable section

variable {p : Word → ℝ} {m n B D L : ℕ} {W V : Finset Word}

structure Readings (T : Scale p) (G : Design) (P : Trials V m)
    (r : Word) (i : Fin m) (B D L : ℕ) where
  row : Choice m → Trace (T.tick (center p r B D))
  localRow : Bool → Finset Word → ℝ
  error : ∀ a, ∀ u ∈ Set.Icc (G.start*T.tick (center p r B D)) (T.tick (center p r B D)),
    |(row a).g u - localRow (a i) (P.S a u ∩ ball r L)| ≤ G.tol/2
  jump : ∀ a, ∀ u ∈ Set.Icc (G.start*T.tick (center p r B D)) (T.tick (center p r B D)),
    pulse (G.a*T.tick (center p r B D)) (2*(G.a*T.tick (center p r B D))) G.η u ≤
      localRow true (P.S a u ∩ ball r L) - localRow false (P.S a u ∩ ball r L)

def readGroup (T : Scale p) (G : Design) (P : Trials V m)
    (C : Plan p W m n B D) (hm : 0 < m)
    (R : Design.Resolution G (#(nodes L)) (T.low B * T.low 1^2))
    (w : ↥W) (i : Fin m)
    (data : Readings T G P (anchor C w i) i B D L)
    (t : ℝ) (ht : t ∈ Set.Icc (R.h*duration T C w hm) (2*(R.h*duration T C w hm))) :
    Sensor P.S (groupSites C w L) i (#(nodes L)) R.K t := by
  let r := anchor C w i
  have a := center_mem p r B D
  have g := duration_band T C w hm i
  have lower : (T.low B * T.low 1^2) * duration T C w hm ≤ T.tick (center p r B D) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left g.1 (T.low_pos B).le).trans (T.reach _ _ _ a)
  have upper : T.tick (center p r B D) ≤ duration T C w hm :=
    (T.below _ _ (ball_mem.mp a).1).trans g.2
  exact {
    window := G.resolutionData R (duration_pos T C w hm) (T.pos _) lower upper ht
    localSites := ball r L
    inside := part_sites C w i L
    small := ball_size _ _
    row := data.row
    isolated := data.localRow
    approx := data.error
    tie := data.jump }

/-- Inputs involving only a single fixed priority, independently of
how different trials start or cross. -/
structure Actual (T : Scale p) (P : Trials V m) : Prop where
  upper : ∀ a w, P.A a w ≤ T.tick w
  region : ∀ v : ↥V, ∀ w, w ∈ P.Q.region v ↔ w ∈ V ∧ v.val <+: w
  bounded : ∀ v : ↥V, ∀ s, (P.Q.loss v).valid s → s.Nonempty →
    p v.val / (10*5^s.card) ≤ (P.Q.loss v).d s

/-- Local input to the finite-rule theorem. The tree provides the same
constants for all finite collections of disjoint marked buffers. The
number of observations and time resolution do not occur here. -/
def Measured (T : Scale p) :=
  ∀ D : ℕ, ∃ G : Design, ∃ B L : ℕ, ∀ {m n : ℕ} {W : Finset Word}
    (C : Plan p W m n B D),
    (∀ w w' : ↥W, ∀ i j : Fin m, ∀ u, u ∈ ball (anchor C w i) L →
      u ∈ ball (anchor C w' j) L → w = w' ∧ i = j) →
    ∃ V : Finset Word, W ⊆ V ∧ (∀ w : ↥W, groupSites C w L ⊆ V) ∧
      ∃ P : Trials V m, Actual T P ∧
      ∀ w : ↥W, ∀ i : Fin m, Nonempty (Readings T G P (anchor C w i) i B D L)

end
end Ties
