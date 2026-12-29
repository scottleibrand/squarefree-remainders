import Earns

/-! At a fixed priority a positive row entry occurs precisely at a
bottom split. Erasing one such split permits induction even if the
maximum chargeable duration is zero. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {Q : Priority p} {S V : Finset Word} {w : Word}

def score (Q : Priority p) (S : Finset Word) := row p (Q.order S)

def Bottom (V : Finset Word) (a : Word) := ∀ b ∈ V, a <+: b → a = b

def Signs (Q : Priority p) := ∀ V, Ancestral V → ∀ a ∈ V,
  0 < score Q V a ↔ Bottom V a

lemma score_absent (Q : Priority p) (e : Ancestral V) (g : w ∉ V) : score Q V w = 0 := by
  apply no_row
  intro u hu h
  exact g ((e _ (Q.mem.mp hu)).2 w List.nil_prefix h)

lemma score_nil (Q : Priority p) (w : Word) : score Q ∅ w = 0 :=
  score_absent _ empty_tree (notMem_empty _)

lemma erase_closed (e : Ancestral V) (b : Bottom V w) : Ancestral (V.erase w) := by
  intro u hu
  obtain ⟨ne,h⟩ := mem_erase.mp hu
  refine ⟨List.nil_prefix,fun x hx g => mem_erase.mpr ⟨?_,(e u h).2 _ hx g⟩⟩
  rintro rfl
  exact ne (b _ h g).symm

lemma has_bottom (h : V.Nonempty) : ∃ a ∈ V, Bottom V a := by
  obtain ⟨a,e,g⟩ := V.exists_max_image List.length h
  exact ⟨a,e,fun b hb q => q.eq_of_length (le_antisymm q.length_le (g b hb))⟩

structure Charge (V : Finset Word) (c : Word → ℝ) : Prop where
  nn : ∀ x, 0 ≤ c x
  off : ∀ x, x ∉ V → c x = 0

variable {c : Word → ℝ}

theorem next_charge (e : Ancestral V) (s : Signs Q) (C : Charge V c) (h : V.Nonempty) :
    ∃ a ∈ V, ∃ u ≥ 0, Ancestral (V.erase a) ∧
      Charge (V.erase a) (fun j => c j - u*score Q V j) := by
  let G := score Q V
  let A := V.filter (fun i => 0 < G i)
  obtain ⟨v,hv,bv⟩ := has_bottom h
  have ne : A.Nonempty := ⟨v,mem_filter.mpr ⟨hv,(s V e v hv).mpr bv⟩⟩
  obtain ⟨a,ha,small⟩ := A.exists_min_image (fun i => c i/G i) ne
  obtain ⟨inV,pos⟩ := mem_filter.mp ha
  let u := c a/G a
  have lo : 0 ≤ u := div_nonneg (C.nn _) pos.le
  refine ⟨a,inV,u,lo,erase_closed e ((s V e a inV).mp pos),⟨?_,?_⟩⟩
  · intro j
    apply sub_nonneg.mpr
    by_cases hb : 0 < G j
    · have inV' : j ∈ V := by
        by_contra g
        exact hb.ne' (score_absent _ e g)
      exact (le_div_iff₀ hb).mp (small j (mem_filter.mpr ⟨inV',hb⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos lo (not_lt.mp hb)).trans (C.nn j)
  · intro j hj
    by_cases eq : j = a
    · subst j
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ pos.ne').symm
    · have h' : j ∉ V := fun h' => hj (mem_erase.mpr ⟨eq,h'⟩)
      rw [C.off j h',score_absent Q e h',mul_zero,sub_zero]

theorem peel (e : Ancestral V) (s : Signs Q) (C : Charge V c) :
    ∃ A, Times V A ∧ ∀ j, Earns (fun t => score Q (active V A t) j) (c j) := by
  induction V using Finset.strongInductionOn generalizing c with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with empty|ne
    · subst V
      have h (t) : active ∅ 0 t = ∅ := by ext; simp
      refine ⟨0,⟨fun _ => le_rfl,fun _ _ => rfl,fun t => by rw [h]; exact empty_tree⟩,?_⟩
      intro j
      simp only [C.off j (notMem_empty _),h,score_nil]
      exact ⟨by simp,by simp⟩
    obtain ⟨w,hw,u,hu,tree,cost⟩ := next_charge e s C ne
    obtain ⟨A,times,pay⟩ := ih _ (erase_ssubset hw) tree cost
    refine ⟨advance V A u,times.extend (erase_subset _ _) e hu,fun j => ?_⟩
    have h := earn_step (erase_subset _ _) times hu (fun S => score Q S j) (score_nil Q j) (pay j)
    rw [show c j = u * score Q V j + (c j-u*score Q V j) by ring]
    exact h

#print axioms next_charge
#print axioms peel
end
end Ties
