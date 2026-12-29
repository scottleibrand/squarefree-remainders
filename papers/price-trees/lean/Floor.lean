import Reading

/-! At a fixed positive fraction of a block's own time every active
test has a bounded footprint there. This bound is insensitive to the
global tree and the size of the terminal level. -/

namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {T : Scale p} {m K : ℕ} {V : Finset Word} {P : Trials V m}

def toll (k : ℕ) : ℝ := 1/(50*5^(nodes k).card)
lemma toll_pos (k : ℕ) : 0 < toll k := by unfold toll; positivity

namespace Actual

theorem in_ball {k : ℕ} {ε : ℝ}
    (limit : ∀ x y, x <+: y → x.length+k < y.length → T.tick y ≤ ε*T.tick x)
    (v : ↥V) {t : ℝ} (ht : 0 < t) (scale : ε*T.tick v.val ≤ t)
    (i : Sample m K) (A : Actual T P) :
    samples P.S t i ∩ P.Q.region v ⊆ ball v.val k := by
  intro w hw
  obtain ⟨ha,hr⟩ := mem_inter.mp hw
  have h := ((A.region v w).mp hr).2
  have hclk : 1 ≤ clock i.2 := by unfold clock; simp
  have e := (one_mul t).symm.trans_le (mul_le_mul_of_nonneg_right hclk ht.le)
  have time := (P.stops i.1 w _ (ht.trans_le e)).mp ha
  apply ball_mem.mpr
  refine ⟨h,?_⟩
  by_contra! bad
  exact ((time.trans_le (A.upper _ _)).not_ge ((limit _ _ h bad).trans (scale.trans e)))

theorem crossing_cost {k : ℕ} {ε : ℝ}
    (limit : ∀ x y, x <+: y → x.length+k < y.length → T.tick y ≤ ε*T.tick x)
    (v : ↥V) {t : ℝ} (ht : 0 < t) (scale : ε*T.tick v.val ≤ t)
    (i j : Sample m K)
    (h : Cross (samples P.S t i ∩ P.Q.region v) (samples P.S t j ∩ P.Q.region v))
    (A : Actual T P) :
    toll k * p v.val ≤
      (P.Q.loss v).d ((samples P.S t i ∩ samples P.S t j) ∩ P.Q.region v)/5 := by
  let a := samples P.S t i
  let b := samples P.S t j
  let z := (a ∩ b) ∩ P.Q.region v
  have ha : P.Q.legal a := P.legal _ _
  have hb : P.Q.legal b := P.legal _ _
  have he : (a ∩ P.Q.region v) ∩ (b ∩ P.Q.region v) = z := by
    ext; simp [z]
  have ne : z.Nonempty := he ▸ P.Q.rooted v a b ha hb h
  have lo := A.bounded v z (P.Q.localOK v _ (P.Q.meet _ _ ha hb)) ne
  have sub : z ⊆ a ∩ P.Q.region v := by rw [←he]; exact inter_subset_left
  have ub : z.card ≤ #(nodes k) :=
    (card_le_card (sub.trans (in_ball limit v ht scale i A))).trans (ball_size _ _)
  have pow : (5:ℝ)^z.card ≤ 5^(nodes k).card := pow_le_pow_right₀ (by norm_num) ub
  calc
    toll k * p v.val = p v.val / (10 * 5^(nodes k).card) / 5 := by
      unfold toll
      ring
    _ ≤ p v.val / (10 * 5^z.card) / 5 := by
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (T.price _).le (by positivity)
          (mul_le_mul_of_nonneg_left pow (by norm_num))) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right lo (by norm_num)

end Actual
#print axioms Actual.crossing_cost
end
end Ties
