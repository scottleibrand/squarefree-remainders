import BendWords
namespace TripleBend
open Real TripleCount TripleEntropy
noncomputable section

def rates (v : ℝ) (K i : ℕ) :=
  if i < bendIndex v K then 1 / flatBend (node K i) else v

structure RootRate (v : ℝ) : Prop where
  range : v ∈ Set.Ioo (1/log 3) 1
  eq : equation v = 0

variable {v : ℝ}
lemma RootRate.pos (h : RootRate v) : 0 < v := (one_div_pos.mpr gp0).trans h.range.1
lemma RootRate.cut (h : RootRate v) : 3/2 < TripleEntropy.join v ∧
    TripleEntropy.join v < 159/100 := join_range h.pos h.eq

def RootRate.slope (h : RootRate v) : CapHistory.Slope :=
  ⟨TripleEntropy.join v,by linarith [h.cut.1],by linarith [h.cut.2]⟩

lemma cutExact (v : ℝ) (K : ℕ) :
    CapHistory.horizon (TripleEntropy.join v) K = bendIndex v K := by
  rw [CapHistory.horizon,bendIndex,hingeJoin]
  congr 1;ring

lemma nodeMono (K : ℕ) : Monotone (node K) := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg K)

lemma flatAnti : Antitone flatBend := by
  intro x y e
  let u := max ((3:ℝ)/2) x
  let w := max ((3:ℝ)/2) y
  have a : 1 < u := lt_max_of_lt_left (by norm_num)
  have d : u ≤ w := max_le_max le_rfl e
  have r : w/(w-1) ≤ u/(u-1) := by
    rw [div_le_div_iff₀ (by linarith : 0 < w-1) (by linarith : 0 < u-1)]
    linarith
  exact log_le_log (div_pos (by linarith : 0 < w) (by linarith)) r

lemma RootRate.lastBend (h : RootRate v) :
    flatBend (TripleEntropy.join v) = 1/v := by
  rw [flatBend,max_eq_right h.cut.1.le,top h.pos]

lemma bendZero (v : ℝ) : bendIndex v 0 = 0 := by simp [bendIndex]

lemma beforeJoin (h : RootRate v) {i K : ℕ} (u : i < bendIndex v K) :
    node K i ≤ TripleEntropy.join v := by
  have p : 0 < K := Nat.pos_of_ne_zero fun e => by simp [e,bendZero] at u
  exact (nodeMono K u.le).trans (lastNode h.pos K p)

lemma rateLow (h : RootRate v) (K i : ℕ) : 1 / log 3 ≤ rates v K i := by
  unfold rates
  split
  · exact one_div_le_one_div_of_le (bendPos _) (flatCeiling _)
  exact h.range.1.le

lemma rateCap (h : RootRate v) (K i : ℕ) : rates v K i ≤ v := by
  unfold rates
  split
  next e =>
    have a := flatAnti (beforeJoin h e)
    rw [h.lastBend] at a
    exact (one_div_le_one_div_of_le (one_div_pos.mpr h.pos) a).trans_eq (one_div_one_div v)
  exact le_rfl

lemma rateInc (h : RootRate v) (K : ℕ) : Monotone (rates v K) := by
  intro i j e
  by_cases r : j < bendIndex v K
  · simp only [rates,r,e.trans_lt r,ite_true]
    exact one_div_le_one_div_of_le (bendPos _) (flatAnti (nodeMono K e))
  exact (rateCap h K i).trans_eq (by simp [rates,r])

lemma rateLast (v : ℝ) (K : ℕ) : rates v K (bendIndex v K) = v := by simp [rates]

lemma rate0 (v : ℝ) {K : ℕ} (e : 0 < bendIndex v K) :
    rates v K 0 = 1 / log 3 := by
  simp [rates,e,node,flatBend,show (0:ℝ) ≤ 3/2 by norm_num,bot]

end
end TripleBend
#print axioms TripleBend.rateInc
#print axioms TripleBend.rateCap
