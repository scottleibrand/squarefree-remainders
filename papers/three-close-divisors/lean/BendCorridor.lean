import BendSecants
namespace TripleBend
open Real TripleCount TripleEntropy AiryODE Set
noncomputable section
variable {v : ℝ} {K i : ℕ}

def corridor (h : RootRate v) : Bend.Box where
  a := 1
  b := 2
  u := (1/2)/(centre v*4)
  v := 2/centre v
  ha := zero_lt_one
  hab := by norm_num
  hu := by have := positiveCentre h; positivity
  huv := by have := positiveCentre h;field_simp;norm_num

lemma firstFit (h : RootRate v) (K : ℕ) :
    1/rates v K 0 ∈ Icc (corridor h).a (corridor h).b := by
  have b := ratesPos h K 0
  have y := halfRate.trans (rateLow h K 0)
  change 1 ≤ 1/_ ∧ 1/_ ≤ 2
  rw [le_div_iff₀ b,div_le_iff₀ b]
  constructor <;> linarith [rateCap h K 0,h.range.2]

lemma beforeBounds (h : RootRate v) (r : i < bendIndex v K) :
    flatBend (node K i) ∈ Icc (1:ℝ) 2 := by
  have l := belowBend h.range h.eq (beforeJoin h r)
  have u : 1 ≤ 1/v := (le_div_iff₀ h.pos).mpr (by linarith [h.range.2])
  exact ⟨u.trans l, (flatCeiling _).trans gpHigh⟩

lemma sampledMean (v : ℝ) (r : i < bendIndex v K) :
    Bend.means (rates v K) i = flatBend (node K i) := by
  rw [Bend.means,rates,ite_eq_left r,one_div_one_div]

lemma costRange (h : RootRate v) (pk : 0 < K) (r : i < bendIndex v K) :
    lowerCharge v K i ∈ Icc (corridor h).u (corridor h).v := by
  have a := positiveCentre h
  have b := bendPos (node K i)
  have p := beforeBounds h r
  have y := (nodeMono K (Nat.succ_le_of_lt r)).trans (lastNode h.pos K pk)
  have d := Shape.slopeLow (show node K (i+1) ≤ 2 by linarith [h.cut.2])
  have m : centre v ≤ centre v*flatBend (node K i)^2 :=
    le_mul_of_one_le_right a.le (one_le_pow₀ p.1)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le p.2 2) a.le
  norm_num at z
  unfold lowerCharge
  constructor
  · exact (div_le_div_of_nonneg_left (by norm_num) (a.trans_le m) z).trans
      (div_le_div_of_nonneg_right d (a.trans_le m).le)
  exact (div_le_div_of_nonneg_right (Shape.slopeUp _) (a.trans_le m).le).trans
    (div_le_div_of_nonneg_left (by norm_num) a m)

theorem corridorFit (h : RootRate v) (pk : 0 < K) (e : elbow K ≤ bendIndex v K) :
    (corridor h).fits (Bend.means (rates v K)) (lowerCharge v K) (elbow K) (spanSize v K) := by
  intro j _ r
  rw [spanSize,Nat.add_sub_of_le e] at r
  rw [sampledMean v r]
  exact ⟨beforeBounds h r,costRange h pk r⟩

end
end TripleBend
#print axioms TripleBend.corridorFit
