import PressureMatch
import Rigidity.PriceCut
import Rigidity.SpectralWords

/-! No density or variational argument. This is an exact equality
of the two sets of admissible infinite price trees. -/
namespace Ties.Link
open Real Finset Rigidity
open scoped Classical
noncomputable section
variable {p : Word → ℝ}

lemma of_box (x : PriceBox) : Growth (priceAt x) := by
  refine ⟨priceAt_pos x,?_,?_⟩
  · intro w b
    rw [priceAt_child]
    linarith [mul_le_mul_of_nonneg_left (x w b).property.1 (priceAt_pos x w).le]
  intro w b
  rw [priceAt_child,mul_comm]
  exact mul_le_mul_of_nonneg_right (x w b).property.2 (priceAt_pos x w).le

def as_box (H : Growth p) : PriceBox := fun w b =>
  ⟨p (w++[b])/p w,(le_div_iff₀ (H.pos w)).mpr (by linarith [H.lower w b]),
    (div_le_iff₀ (H.pos w)).mpr (H.upper w b)⟩

lemma box_prices (H : Growth p) (o : p [] = 1) : priceAt (as_box H) = p := by
  funext w
  induction w using List.reverseRecOn with
  | nil => rw [priceAt,o]
  | append_singleton w b ih =>
    rw [priceAt_child,ih]
    exact mul_div_cancel₀ _ (H.pos w).ne'

theorem agree (x : PriceBox) : priceAdmissible x ↔ LocalTests (priceAt x) := by
  rw [local_equiv (q:=fun w => priceAt (priceShift w x)) (of_box x)
    (fun _ => of_box _) (fun w i => priceAt_append w i x)]
  constructor
  · intro a u S h v
    obtain ⟨W,hin,hmem,ho⟩ := price_enumerate S
    have f (i) (w) (t : w <+: W i) : ∃ j, W j = w :=
      (hmem w).mp ((h (W i) ((hmem _).mpr ⟨i,rfl⟩)).2 w List.nil_prefix t)
    obtain ⟨L,y⟩ := spectralLabels_exists W hin f ho
    have hk : 2 ≤ S.card+1 := Nat.succ_le_succ (card_pos.mpr v)
    have i : lowerIdeal L univ := fun _ _ _ _ => mem_univ _
    have ne : (univ : SplitSet (S.card+1)).Nonempty :=
      ⟨⟨0,by omega⟩,mem_univ _⟩
    have z := a u hk y univ i ne
    have e : univ.image W = S := by ext w; simp [hmem]
    rwa [pressure_match hk y (of_box _) (priceAt_cone _ y) i,e] at z
  intro h u k hk L W y A i ne
  rw [pressure_match hk y (of_box _) (priceAt_cone _ y) i]
  exact h u _ ((chronology y).closed_image i) (image_nonempty.mpr ne)

theorem exact_space : Set.range (fun x : PriceSpace => priceAt x.val) =
    {p | Growth p ∧ p [] = 1 ∧ LocalTests p} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨of_box _,rfl,(agree _).mp x.property⟩
  rintro ⟨H,o,X⟩
  have t := box_prices H o
  exact ⟨⟨as_box H,(agree _).mpr (t.symm ▸ X)⟩,t⟩

#print axioms Ties.Link.agree
#print axioms Ties.Link.exact_space
end
end Ties.Link
