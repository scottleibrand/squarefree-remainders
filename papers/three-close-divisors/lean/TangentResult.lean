import TangentTransport
namespace CapHistory
open Real Tangent PowerGate
noncomputable section

variable {v η L : ℝ} {D : Two v (8*η)} {b : Wall}

def visitCharge (D : Two v (8*η)) (b : Wall) (L w m B t : ℝ) :=
  tariff w m B (8*η) t D.N * tabFactor (8*η) L *
    secondLoss η * (1+max 0 (t-b 0))

def bareRate (D : Two v (8*η)) (b : Wall) (T t : ℝ) :=
  exp (t-(1-v)*T) * unmarked D b t

lemma secondPos (he : 0 < η) : 0 < secondLoss η := by
  have u := payPos he
  have w := firstPos he
  unfold secondLoss;positivity

theorem visitChargeNN (D : Two v (8*η)) (b : Wall) (he : 0 < η)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) (L B t : ℝ) :
    0 ≤ visitCharge D b L w m B t := by
  have p := (exp_pos _).le.trans (tariffFloor hw hm B (8*η) t D.N)
  have k := secondPos he
  have a := le_max_left 0 (t-b 0)
  unfold visitCharge tabFactor;positivity

/-- All dependence on selected words, extra marks and visits is
accounted for by an explicit scalar multiplying unmarked survival. -/
theorem priceUnmarked (base : D.j=0) (z : Sandwich D b L) (a : Barrier v η b)
    (hd : 8*η ≤ 1) {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) {k : ℕ}
    (wall : exactWall D k m) (T B : ℝ) (u : Hist) :
    price D T w m B k u ≤ visitCharge D b L w m B (u 0) * bareRate D b T (u 0) := by
  have p := (exp_pos _).le.trans (tariffFloor hw hm B (8*η) (u 0) D.N)
  obtain ⟨_,s,r,_⟩ := a.support 0
  have g : η < v := by linarith [a.small]
  have q := D.hv
  apply (paidPrice base z hd hm hw wall T B u).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (paidUnmarked z a g u) p)
    (show 0 ≤ costChange v D.N (u 0) T by unfold costChange;positivity)).trans_eq ?_
  rw [visitCharge,bareRate,← cancelPref D.hv D.N]
  ring

end
end CapHistory
#print axioms CapHistory.priceUnmarked
