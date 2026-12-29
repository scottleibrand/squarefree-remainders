import Rigidity.AtomInputs

/-! A transport may lose a bonus for a constant column. Charging
the ratio two on the moved mass pays even this loss. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k n : ℕ} {L : SplitRows k} {v : Slot k} {p : Prices k} {C : PressCuts p}
  {U : SplitSet k} {q : BitColumn k → ℝ} {t ε : ℝ}
  {A B : BitColumn k → Prop} {G : BitColumn k → BitColumn k}

private theorem move_zero (hq : q ∈ probVectors (BitColumn k))
    (he : 0 < ε) (hG : ∀ x, ¬ A x → G x = x) {loss : Prop}
    (hL : ∀ x, A x → pressLetters L U (pressBlack k) x → loss) :
    (pressZero L U q - pressZero L U (transportLaw q G ε)) ≤
      ε * (if loss then eventMass q A else 0) := by
  let Z := pressLetters L U (pressBlack k)
  have h := transport_sum q G ε (fun x => if Z x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  let f := fun x => if Z (G x) then q x else 0
  change pressZero L U (transportLaw q G ε) = (1-ε)*pressZero L U q + ε*∑ x, f x at h
  rw [h,show pressZero L U q - ((1-ε)*pressZero L U q + ε*∑ x, f x) =
    ε*(pressZero L U q - ∑ x, f x) by ring]
  apply mul_le_mul_of_nonneg_left _ he.le
  change (∑ x, if Z x then q x else 0) - ∑ x, f x ≤ _
  unfold eventMass
  rw [← sum_sub_distrib,ite_sum_zero]
  refine sum_le_sum fun x _ => ?_
  have hp : 0 ≤ f x := by unfold f; split; exact hq.1 _; exact le_rfl
  by_cases hx : A x
  · by_cases hz : Z x
    · simp only [hz,hL x hx hz,hx,↓reduceIte]
      linarith
    simp only [hz,hx,↓reduceIte]
    split <;> linarith [hq.1 x]
  simp [f,hG x hx,hx]

private theorem transport_feasible (hq : q ∈ splitLaws L n)
    (he : 0 < ε) (he' : ε < 1)
    (hg : ∀ x, liftBits x ∈ rowSpace L n → liftBits (G x) ∈ rowSpace L n) :
    transportLaw q G ε ∈ splitLaws L n := by
  refine ⟨transportLaw_prob hq.1 he he' G, fun x hx => ?_⟩
  have hzero : finitePush G q x = 0 := by
    rw [finitePush,sum_filter]
    refine sum_eq_zero fun y _ => ?_
    split
    case isFalse => rfl
    rename_i e
    exact hq.2 y fun hy => hx (e ▸ hg y hy)
  simp [transportLaw,hzero,hq.2 x hx]

private theorem transport_charge (hq : q ∈ probVectors (BitColumn k))
    (he : 0 < ε) (hG : ∀ x, ¬ A x → G x = x) {loss : Prop}
    (hv : v ∈ U) (ht : pressFloor p U t)
    (hL : ∀ x, A x → pressLetters L U (pressBlack k) x → loss) :
    pressReward t * (pressZero L U q - pressZero L U (transportLaw q G ε)) ≤
      p v * (ε * (eventMass q A * log (if loss then 2 else 1))) := by
  have h := move_zero hq he hG hL
  have hlog : 0 ≤ log 2 := by positivity
  have h₁ : 0 ≤ pressReward t := mul_nonneg hlog ht.1
  refine (mul_le_mul_of_nonneg_left h h₁).trans ?_
  by_cases hl : loss
  · rw [ite_eq_left hl,ite_eq_left hl]
    have hm : 0 ≤ eventMass q A := sum_nonneg fun x _ => by split; exact hq.1 _; exact le_rfl
    have hv' : t ≤ p v := by linarith [ht.1,ht.2 v hv]
    unfold pressReward
    linarith [mul_le_mul_of_nonneg_right hv'
      (mul_nonneg he.le (mul_nonneg hm hlog))]
  simp [hl]


theorem atom_transport (k : ℕ) : atomTransport k := by
  intro L n p C U q t hp ht hq hm v hv F A B loss hs hL hh hB hinj
  by_contra! hc
  let c : ℝ := if loss then 2 else 1
  have hc₀ : 0 < c := by unfold c; split <;> norm_num
  have hc₂ : c ≤ 2 := by unfold c; split <;> norm_num
  let G := fun x => if A x then F x else x
  obtain ⟨ε,he,he',hsmall⟩ := transport_small_ratio hc₀ hc₂ hq.1 hc G
  have hg (x) (hx : A x) : G x = F x := ite_eq_left hx
  have hg' (x) (hx : ¬ A x) : G x = x := ite_eq_right hx
  let r := transportLaw q G ε
  have hr : r ∈ splitLaws L n := by
    refine transport_feasible hq he he' ?_
    intro x hx
    unfold G
    split
    · exact hs x ‹_› hx
    exact hx
  let d := ε * (eventMass q A * log c)
  let D := fun u => partitionEntropy r (pressLetters L (C.mask u ∩ U)) -
    partitionEntropy q (pressLetters L (C.mask u ∩ U))
  have hlo (u) (hu : C.order u ≤ C.order v) : d < D u := by
    apply transport_improves_ratio hc₀ hq.1 (pressLetters_equiv ..) he he' hg' _ _ hsmall
    · intro x hx y hxy
      rw [hg x hx] at hxy
      exact hB u hu x hx y hxy
    intro x hx y hy hxy
    rw [hg x hx,hg y hy] at hxy
    exact hinj u hu x hx y hy hxy
  have hhi (u) (hu : ¬ C.order u ≤ C.order v) : 0 ≤ D u := by
    refine sub_nonneg.mpr (transport_later hq.1 (pressLetters_equiv ..) he he' ?_)
    intro x j hj
    by_cases hx : A x
    · rw [hg x hx]
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      exact (hh x hx j h₂ (lt_of_lt_of_le (lt_of_not_ge hu) (mem_filter.mp h₁).2)).symm
    rw [hg' x hx]
  have hpos : 0 < ∑ u, if C.order u ≤ C.order v then C.w u else 0 := by
    rw [C.recover]
    exact hp _
  obtain ⟨u,hu,hpos⟩ : ∃ u ∈ univ, 0 < if C.order u ≤ C.order v then C.w u else 0 := by
    by_contra! h
    exact hpos.not_ge (sum_nonpos h)
  have hs' : p v * d < C.score L U r - C.score L U q := by
    rw [← C.recover, sum_mul,PressCuts.score,PressCuts.score,← sum_sub_distrib]
    apply sum_lt_sum
    · intro a _
      rw [← mul_sub]
      by_cases ha : C.order a ≤ C.order v
      · rw [ite_eq_left ha]
        exact mul_le_mul_of_nonneg_left (hlo a ha).le (C.pos a)
      rw [ite_eq_right ha,zero_mul]
      exact mul_nonneg (C.pos a) (hhi a ha)
    refine ⟨u,hu,?_⟩
    rw [← mul_sub]
    split at hpos
    · rename_i hv'
      rw [ite_eq_left hv']
      exact mul_lt_mul_of_pos_left (hlo u hv') hpos
    exact (lt_irrefl _ hpos).elim
  have hh' : pressReward t * (pressZero L U q - pressZero L U r) ≤ p v * d :=
    transport_charge hq.1 he hg' hv ht hL
  have hmax := hm r hr
  unfold PressCuts.objective at hmax
  linarith

end
end Rigidity
