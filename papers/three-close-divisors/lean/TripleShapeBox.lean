import TripleShapeRange
namespace TripleCount.Shape
open Real TripleEntropy AiryODE
noncomputable section
variable {v H : ℝ} {K i : ℕ}

lemma Regime.ratio (c : Regime v H K) (hv : v ∈ Set.Ioo (1/log 3) 1)
    (i : ℕ) : coef v H K i ∈ Set.Icc (1/4) (64/centre v) := by
  have l := baseBox hv c.pk i
  have u := baseBox hv c.pk (i+1)
  have a : 0 < baseline v K i := zero_lt_one.trans_le l.1
  have b : 0 < baseline v K (i+1) := zero_lt_one.trans_le u.1
  have m := c.multRange
  have p := lastBounds v K i
  have d := c.pc
  have pm : 0 < mult H K := zero_lt_one.trans_le m.1
  have pl : 0 < last v K i := zero_lt_one.trans_le p.1
  unfold coef
  constructor
  · rw [le_div_iff₀ (mul_pos a b)]
    linarith only [one_le_mul_of_one_le_of_one_le m.1 p.1,
      mul_le_mul l.2 u.2 b.le (by norm_num)]
  · refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le l.1 u.1)).trans ?_
    exact (mul_le_mul m.2 p.2 pl.le (by positivity)).trans (by apply le_of_eq;ring)

def box (v : ℝ) (pc : 0 < centre v) : Bend.Box where
  a := 1
  b := 2
  u := 1/8
  v := 128/centre v + 1
  ha := zero_lt_one
  hab := by norm_num
  hu := by norm_num
  huv := by linarith [show 0 < 128/centre v by positivity]

lemma belowTwo (hv : v ∈ Set.Ioo (1/log 3) 1) (hk : 0 < K)
    (hi : i ≤ bendIndex v K) : node K i ≤ 2 := by
  rw [node,div_le_iff₀ (by positivity : 0 < (K:ℝ))]
  exact_mod_cast hi.trans (bendRound hv K).1

theorem Regime.inBox (c : Regime v H K) (hv : v ∈ Set.Ioo (1/log 3) 1)
    (hi : i < bendIndex v K) :
    offer v H K i ∈ Set.Icc (box v c.pc).u (box v c.pc).v := by
  have m := c.ratio hv i
  have l := slopeLow (belowTwo hv c.pk hi.le)
  have d := c.pc
  constructor
  · exact le_trans (by norm_num [box] : (box v c.pc).u ≤ 1/2*(1/4))
      (mul_le_mul l m.1 (by norm_num) (slopePos _).le)
  · have a : 0 ≤ coef v H K i := le_trans (by norm_num) m.1
    refine (mul_le_mul (slopeUp _) m.2 a (by norm_num)).trans ?_
    change 2*(64/centre v) ≤ 128/centre v + 1
    linarith [show 2*(64/centre v) = 128/centre v by ring]

lemma rangeS {ε ξ : ℝ} {N : ℕ} {s : ℕ → ℝ}
    (hv : v ∈ Set.Ioo (1/log 3) 1) (a : Tent.Witness v ε ξ N K s) (i : ℕ) :
    s i ∈ Set.Icc (1:ℝ) 2 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  exact ⟨((le_div_iff₀ vp).mpr (by linarith [hv.2] : (1:ℝ)*v ≤ 1)).trans (a.band i).1,
    (a.band i).2.trans (by linarith [log_three_lt_d9])⟩
end
end TripleCount.Shape
#print axioms TripleCount.Shape.Regime.inBox
