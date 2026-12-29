import Rigidity.SharpTiedPolicy

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

def tied_atomTransport (k : ℕ) : Prop :=
  ∀ {L : SplitRows k} {n : ℕ} {p : Prices k} {C : PressCuts p} {U : SplitSet k}
    {q : BitColumn k → ℝ} {t : ℝ},
    (∀ i, 0 < p i) → tiedFloor p U t → q ∈ splitLaws L n →
    (∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q) →
    ∀ v ∈ U, ∀ (F : BitColumn k → BitColumn k) (A B : BitColumn k → Prop) (loss : Prop),
    (∀ x, A x → liftBits x ∈ rowSpace L n → liftBits (F x) ∈ rowSpace L n) →
    (∀ x, A x → pressLetters L U (pressBlack k) x → loss) →
    (∀ x, A x → ∀ j ∈ U, C.order v < C.order j → splitLetter L j (F x) = splitLetter L j x) →
    (∀ u, C.order u ≤ C.order v → ∀ x, A x → ∀ y,
      pressLetters L (C.mask u ∩ U) (F x) y → B y) →
    (∀ u, C.order u ≤ C.order v → ∀ x, A x → ∀ y, A y →
      pressLetters L (C.mask u ∩ U) (F x) (F y) → pressLetters L (C.mask u ∩ U) x y) →
    eventMass q A ≤ (if loss then 2 else 1) * eventMass q B

end
end Rigidity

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
    (hv : v ∈ U) (ht : tiedFloor p U t)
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


theorem tied_atom_transport (k : ℕ) : tied_atomTransport k := by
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

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {U : SplitSet k} {p : Prices k} {C : PressCuts p}
  {v : Slot k} {t : ℝ} {q : BitColumn k → ℝ}

theorem tied_atom_compare (hT : tied_atomTransport k) (hpos : ∀ i, 0 < p i)
    (ht : tiedFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hv : v ∈ U) (x : BitColumn k)
    (hn : ¬atomLinked (atomAfter L n U C v x) (L.left v) (L.right v))
    (a : Fin 3) (E : Fin 3 → Prop) (f g : Bool → Bool)
    (hf : (∀ a, f a = a) ∨ atomFree (atomAfter L n U C v x) (L.left v))
    (hg : (∀ a, g a = a) ∨ atomFree (atomAfter L n U C v x) (L.right v))
    (he : ∀ b d, bitCode b d = a → E (bitCode (f b) (g d)))
    (hi : ∀ b d b' d', bitCode b d = a → bitCode b' d' = a →
      bitCode (f b) (g d) = bitCode (f b') (g d') → b = b' ∧ d = d') :
    atomMass q (atomPart (atomAfter L n U C v x) L v a) ≤
    (if a = 0 then 2 else 1) * atomMass q {y ∈ atomAfter L n U C v x | E (letterCode L v y)} := by
  let X := atomAfter L n U C v x
  let i := L.left v
  let j := L.right v
  let F (y : BitColumn k) := atomPut X i j (f (y i)) (g (y j)) y
  let B (y : BitColumn k) := (∀ u ∈ U, C.order v < C.order u →
    splitLetter L u x = splitLetter L u y) ∧ E (letterCode L v y)
  have hB : atomMass q {y ∈ X | E (letterCode L v y)} = eventMass q B := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : liftBits y ∈ rowSpace L n
    · have hb : (y ∈ {y ∈ X | E (letterCode L v y)}) ↔ B y := by
        simp only [Set.mem_ofPred_eq,X,atomAfter,atomHistory,hy,true_and,B]
        rfl
      by_cases h : B y <;> simp [hb,h]
    simp [hq.2 y hy]
  have hF (y) (hy : y ∈ X) : F y ∈ X := atomChange atomHistory_closed hy i j f g hf hg hn
  have hcode (y) : letterCode L v (F y) = bitCode (f (y i)) (g (y j)) := by
    rw [letter_bit]
    exact congrArg₂ bitCode (atomPut_left hn _ _ _) (atomPut_right _ _ _ _ _ _)
  have hslot (u) (hu : C.order u ≤ C.order v) : v ∈ C.mask u ∩ U :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hv⟩
  have hA (y) (hy : y ∈ atomPart X L v a) : bitCode (y i) (y j) = a :=
    (letter_bit y L v).symm.trans hy.2

  rw [hB]
  have h := hT (C := C) hpos ht hq hm v hv F (fun y => y ∈ atomPart X L v a) B (a = 0)
  have heq : (if a = 0 then (2:ℝ) else 1) =
      @ite ℝ (a = 0) (Classical.propDecidable _) 2 1 := by by_cases ha : a = 0 <;> simp [ha]
  rw [heq]
  apply h
  · exact fun y hy _ => (hF y hy.1).1
  · intro y hy hzero
    have h0 := (hzero v hv).symm
    exact (show letterCode L v y = a from hy.2).symm.trans
      ((letterCode_iff.mpr h0).trans (by simp [letter_bit,pressBlack,bitCode]))
  · intro y hy u hu hlt
    exact ((hF y hy.1).2 u hu hlt).symm.trans (hy.1.2 u hu hlt)
  · intro w hw y hy z h
    refine ⟨fun u hu hlt => ((hF y hy.1).2 u hu hlt).trans (h u ?_),?_⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw.trans hlt.le⟩,hu⟩
    rw [← letterCode_iff.mpr (h v (hslot _ hw)),hcode]
    exact he _ _ (hA y hy)
  intro w hw y hy z hz h
  have hd := letterCode_iff.mpr (h v (hslot _ hw))
  rw [hcode,hcode] at hd
  obtain ⟨h₁,h₂⟩ := hi _ _ _ _ (hA y hy) (hA z hz) hd
  have hd' : liftBits (F y) - liftBits (F z) = liftBits y - liftBits z := by
    unfold F
    rw [← h₁,← h₂]
    exact atomPut_delta hy.1 hz.1 h₁ h₂ _ _
  rw [pressLetters_eq,sameCoset,←hd']
  rwa [pressLetters_eq] at h

private theorem flip_target (c b d : Bool) :
    (bitCode (if c then !b else b) (if c then d else !d) = 0) ↔ bitCode b d ≠ 0 := by
  cases c <;> cases b <;> cases d <;> decide

private theorem flip_bits (c b d b' d' : Bool) (a : Fin 3)
    (h : bitCode b d = a) (h' : bitCode b' d' = a)
    (he : bitCode (if c then !b else b) (if c then d else !d) =
      bitCode (if c then !b' else b') (if c then d' else !d')) : b = b' ∧ d = d' := by
  subst a
  cases c <;> cases b <;> cases d <;> cases b' <;> cases d' <;> simp [bitCode] at h' he ⊢

private theorem sign_bits (b a c : Bool) (h : bitCode a c = signIndex b) : a = b ∧ c = !b := by
  cases b <;> cases a <;> cases c <;> simp [bitCode,signIndex] at h ⊢

theorem tied_atom_weights (hT : tied_atomTransport k) (hpos : ∀ i, 0 < p i)
    (ht : tiedFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hv : v ∈ U) (x : BitColumn k)
    (hn : ¬atomLinked (atomAfter L n U C v x) (L.left v) (L.right v))
    (hf : atomFree (atomAfter L n U C v x) (L.left v) ∨
      atomFree (atomAfter L n U C v x) (L.right v)) :
    atomWeights q (atomAfter L n U C v x) L v := by
  let X := atomAfter L n U C v x
  obtain ⟨c,hc,hc'⟩ : ∃ c : Bool,
      ((∀ a : Bool, (if c then !a else a) = a) ∨ atomFree X (L.left v)) ∧
      ((∀ a : Bool, (if c then a else !a) = a) ∨ atomFree X (L.right v)) := by
    rcases hf with h|h
    · exact ⟨true,.inr h,.inl fun _ => rfl⟩
    exact ⟨false,.inl fun _ => rfl,.inr h⟩
  have hcmp := tied_atom_compare hT hpos ht hq hm hv x hn
  have hflip (a : Fin 3) (E : Fin 3 → Prop) := hcmp a E
    (fun b => if c then !b else b) (fun d => if c then d else !d) hc hc'
  constructor
  · apply hflip 0 (fun j => j ≠ 0) _ (fun b d b' d' => flip_bits c b d b' d' 0)
    intro b d h
    exact fun e => ((flip_target c b d).mp e) h
  · intro b
    have hn' : signIndex b ≠ 0 := by cases b <;> decide
    have h := hflip (signIndex b) (fun j => j = 0)
      (fun a d e => (flip_target c a d).mpr (e ▸ hn'))
      (fun a d a' d' => flip_bits c a d a' d' _)
    rw [ite_eq_right hn',one_mul] at h
    exact h
  intro hl hr b
  have hn' : signIndex b ≠ 0 := by cases b <;> decide
  have he (a d : Bool) (h : bitCode a d = signIndex b) :
      bitCode (!a) (!d) = signIndex (!b) := by
    obtain ⟨rfl,rfl⟩ := sign_bits _ _ _ h
    cases a <;> decide
  have h := hcmp (signIndex b) (fun j => j = signIndex (!b)) Bool.not Bool.not
    (.inr hl) (.inr hr) he (fun a d a' d' e e' _ => by
      rw [(sign_bits _ _ _ e).1,(sign_bits _ _ _ e').1,(sign_bits _ _ _ e).2,(sign_bits _ _ _ e').2]
      exact ⟨rfl,rfl⟩)
  rw [ite_eq_right hn',one_mul] at h
  exact h

end
end Rigidity

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {U : SplitSet k} {p : Prices k} {C : PressCuts p}
  {t : ℝ} {q : BitColumn k → ℝ} {W : RowSpace k}

theorem tied_atom_ratio_history (hpos : ∀ i, 0 < p i)
    (ht : tiedFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hW : pressMask L ⊤ U ≤ W)
    (d : ℕ) (x : BitColumn k) (hx : ∃ y ∈ atomHistory L n U C.order d x, liftBits y ∉ W) :
    atomRatio q W (atomHistory L n U C.order d x) := by
  induction d generalizing x with
  | zero =>
    obtain ⟨z,hz,hz'⟩ := hx
    unfold atomRatio
    have hs : atomMass q (atomTest W (atomHistory L n U C.order 0 x)) = 0 := by
      apply sum_eq_zero
      intro y _
      apply ite_eq_right
      intro hy
      apply hz'
      have he : pressLetters L U z y := fun j hj =>
        (hz.2 j hj (Nat.zero_le _)).symm.trans (hy.1.2 j hj (Nat.zero_le _))
      rw [pressLetters_eq] at he
      exact (W.sub_mem_iff_left hy.2).mp (hW he)
    rw [hs,mul_zero]
    exact mul_nonneg (by norm_num) (atomMass_nonneg hq.1.1 _)
  | succ d ih =>
    by_cases h : ∃ v ∈ U, (C.order v).val = d
    swap
    · rw [atomHistory_idle h] at hx ⊢
      exact ih x hx
    obtain ⟨v,hv,rfl⟩ := h
    let X := atomAfter L n U C v x
    obtain ⟨z,hz,hz'⟩ := hx
    have hf (y) (hy : y ∈ X) :
        atomHistory L n U C.order (C.order v).val y = atomPart X L v (letterCode L v y) :=
      atomHistory_step hv rfl hy
    by_cases he : ∀ y ∈ X, letterCode L v y = letterCode L v z
    · have hE : atomHistory L n U C.order (C.order v).val z = X := by
        rw [hf z hz]
        exact Set.ext fun y => ⟨fun h => h.1,fun h => ⟨h,he y h⟩⟩
      rw [← show _ = atomHistory L n U C.order ((C.order v).val+1) x from hE]
      exact ih z ⟨z,hE.symm ▸ hz,hz'⟩
    have hn : ¬atomLinked X (L.left v) (L.right v) := by
      intro h
      apply he
      intro y hy
      simp [letter_bit,bitCode,h y hy,h z hz]
    have hfree : atomFree X (L.left v) ∨ atomFree X (L.right v) := by
      by_contra! h
      apply he
      intro y hy
      have hl : y (L.left v) = z (L.left v) := by_contradiction fun e => h.1 ⟨y,hy,z,hz,e⟩
      have hr : y (L.right v) = z (L.right v) := by_contradiction fun e => h.2 ⟨y,hy,z,hz,e⟩
      rw [letter_bit,letter_bit,hl,hr]
    have hw := tied_atom_weights (tied_atom_transport k) hpos ht hq hm hv x hn hfree
    apply atomRatio_step hq.1.1 atomHistory_closed hn hw ⟨z,hz,hz'⟩
    intro a hbad
    obtain ⟨y,hy,hy'⟩ := hbad
    have e := hf _ hy.1
    rw [show letterCode L v y = a from hy.2] at e
    change atomRatio q W (atomPart X L v a)
    rw [← e]
    exact ih y ⟨y,by rw [e]; exact hy,hy'⟩


theorem tied_atom_best_bound (hpos : ∀ i, 0 < p i)
    (ht : tiedFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hW : pressMask L ⊤ U ≤ W) (hne : ¬rowSpace L n ≤ W) :
    blockMass q (sameCoset liftBits W) (pressBlack k) ≤ 2/3 := by
  let X := {y : BitColumn k | liftBits y ∈ rowSpace L n}
  have hx : ∃ y ∈ X, liftBits y ∉ W := by
    by_contra! h
    apply hne
    rw [← rowSpace_generated L n]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    exact h _ hy
  have he : atomHistory L n U C.order (k-1) (pressBlack k) = X := atomHistory_full le_rfl
  have h := tied_atom_ratio_history hpos ht hq hm hW (k-1) (pressBlack k) (by rwa [he])
  rw [he] at h
  have ht' : atomMass q X = 1 := by
    refine Eq.trans ?_ hq.1.2
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ X
    · exact ite_eq_left hy
    rw [hq.2 _ hy]
    simp
  have hz : liftBits (pressBlack k) = 0 := by ext; simp [liftBits,pressBlack]
  have h₁ : blockMass q (sameCoset liftBits W) (pressBlack k) = atomMass q (atomTest W X) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ X
    · simp [atomTest,hy,sameCoset,hz]
    simp [hq.2 _ hy]
  unfold atomRatio at h
  rw [ht'] at h
  rw [h₁]
  linarith

theorem tiedOpt_atom (_hc : canonicalRows L) (_hn : n ≤ k-1) (_hp : p ∈ tiedCone L)
    (hpos : ∀ i, 0 < p i)
    (a : Finset (Slot k) → ℝ → BitColumn k → ℝ)
    (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
      ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    ∀ U, pressPiece L U → ∀ t, tiedFloor p U t → ∀ W : RowSpace k,
      pressMask L ⊤ U ≤ W → ¬rowSpace L n ≤ W →
      blockMass (a U t) (sameCoset liftBits W) (pressBlack k) ≤ 2/3 :=
  fun U hU t ht _ hW hne => tied_atom_best_bound hpos ht (legal U t) (best U hU t ht) hW hne

end
end Rigidity
