import Floor

/-! Reduction to local slope measurements at disjoint tied pairs.
The argument below chooses both scales and observation counts. -/

namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {T : Scale p} {G : Design}
  {V W : Finset Word} {m n B D L k : ℕ}
  {P : Trials V m}

def Scale.weight (T : Scale p) (w : Word) := T.tick w * p w

def observe (C : Plan p W m n B D) (hm : 0 < m)
    (R : Design.Resolution G (#(nodes L)) (T.low B * T.low 1^2))
    (limit : ∀ x y, x <+: y → x.length+k < y.length →
      T.tick y ≤ (R.h*T.low n)*T.tick x)
    (sites : ∀ w : ↥W, groupSites C w L ⊆ V)
    (U : Actual T P)
    (read : ∀ w : ↥W, ∀ i, Readings T G P (anchor C w i) i B D L)
    (v : ↥V) (e : v.val ∈ W) : Observation P v (#(nodes L)) R.K := by
  let w : ↥W := ⟨v.val,e⟩
  have pos : 0 < R.h * duration T C w hm := mul_pos R.positive (duration_pos T C w hm)
  refine {
    start := R.h * duration T C w hm
    charge := toll k * p v.val
    nn := pos.le
    sites := groupSites C w L
    inside := ?_
    count := small_sites _ _ _
    events := fun t ht i => readGroup T G P C hm R w i (read w i) t ht
    pay := ?_ }
  · intro x hx
    exact (U.region _ _).mpr
      ⟨sites w hx, (ball_mem.mp (group_inside _ _ _ hx)).1⟩
  · intro t ht i j h
    have scale : R.h*T.low n*T.tick v.val ≤ t := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (duration_low T C w hm) R.positive.le).trans ht.1
    exact Actual.crossing_cost limit v (pos.trans_le ht.1) scale i j h U

theorem Measured.trials (H : Measured T) : TrialInput p T.weight := by
  intro D
  obtain ⟨G,B,L,provide⟩ := H D
  obtain ⟨R⟩ := G.resolve (#(nodes L)) (mul_pos (T.low_pos B) (pow_pos (T.low_pos 1) 2))
  refine ⟨B,#(nodes L),R.K,?_⟩
  intro m n hm
  have hp := mul_pos R.positive (T.low_pos n)
  obtain ⟨k,bound⟩ := T.tail _ hp
  refine ⟨n+L,R.h*T.low n*toll k,mul_pos hp (toll_pos _),?_⟩
  intro W spaced copiesAt
  let C : Plan p W m n B D := fun w => Classical.choice (copiesAt _ w.property)
  obtain ⟨V,sub,sites,P,U,data⟩ := provide C (fun w w' i j u =>
    disjoint_buffers C spaced w w' i j (u:=u))
  let read := fun w i => Classical.choice (data w i)
  refine ⟨V,sub,P,observe C hm R bound sites U read,?_⟩
  intro v e
  let w : ↥W := ⟨v.val,e⟩
  change R.h*T.low n*toll k*(T.tick v.val * p v.val) ≤
    R.h*duration T C w hm * (toll k * p v.val)
  have hl : T.low n * T.tick v.val ≤ duration T C w hm := duration_low T C w hm
  have q := mul_le_mul_of_nonneg_left hl
    (mul_pos (mul_pos R.positive (toll_pos k)) (T.price v.val)).le
  linarith

theorem no_menu (H : Measured T) (mass : PersistentMass T.weight) : ¬ finiteRates p :=
  infinite_rates mass H.trials

#print axioms Measured.trials
#print axioms no_menu
end
end Ties
