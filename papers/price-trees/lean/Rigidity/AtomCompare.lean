import Rigidity.AtomHistory

/-! Price-compatible changes of endpoint bits. Higher differences stay
unchanged. At lower prices the old and new letters together identify
the changed bits, hence the old history can be read back. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {U : SplitSet k} {p : Prices k} {C : PressCuts p}
  {v : Slot k} {t : ℝ} {q : BitColumn k → ℝ}

def bitCode (u v : Bool) : Fin 3 := if u = v then 0 else if u then 2 else 1

theorem letter_bit (x : BitColumn k) (L : SplitRows k) (v : Slot k) :
    letterCode L v x = bitCode (x (L.left v)) (x (L.right v)) := by
  cases h : x (L.left v) <;> cases h' : x (L.right v) <;>
    norm_num [letterCode,splitLetter,liftBits,h,h',bitCode]

def atomAfter (L : SplitRows k) (n : ℕ) (U : SplitSet k) (C : PressCuts p) (v : Slot k)
    (x : BitColumn k) := atomHistory L n U C.order ((C.order v).val+1) x

theorem atomChange {X : Set (BitColumn k)} {x : BitColumn k}
    (hc : atomClosed X) (hx : x ∈ X) (i j : Fin k) (f g : Bool → Bool)
    (hf : (∀ a, f a = a) ∨ atomFree X i) (hg : (∀ a, g a = a) ∨ atomFree X j)
    (hn : ¬atomLinked X i j) :
    atomPut X i j (f (x i)) (g (x j)) x ∈ X := by
  have hu : atomAlter X i (f (x i)) x ∈ X := by
    rcases hf with hf|hf
    · rwa [hf,atomAlter_same hx]
    exact hc _ hf _ _ hx
  unfold atomPut
  rcases hg with hg|hg
  · rw [hg,← atomAlter_cross hn x (f (x i)),atomAlter_same hu]
    exact hu
  exact hc _ hg _ _ hu

theorem atom_compare (hT : atomTransport k) (hpos : ∀ i, 0 < p i)
    (ht : pressFloor p U t) (hq : q ∈ splitLaws L n)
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

structure atomWeights (q : BitColumn k → ℝ) (X : Set (BitColumn k))
    (L : SplitRows k) (v : Slot k) : Prop where
  zero : atomMass q (atomPart X L v 0) ≤ 2 * atomMass q (atomNonzero X L v)
  sign : ∀ b, atomMass q (atomPart X L v (signIndex b)) ≤ atomMass q (atomPart X L v 0)
  swap : atomFree X (L.left v) → atomFree X (L.right v) → ∀ b,
    atomMass q (atomPart X L v (signIndex b)) ≤ atomMass q (atomPart X L v (signIndex (!b)))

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

theorem atom_weights (hT : atomTransport k) (hpos : ∀ i, 0 < p i)
    (ht : pressFloor p U t) (hq : q ∈ splitLaws L n)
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
  have hcmp := atom_compare hT hpos ht hq hm hv x hn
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
