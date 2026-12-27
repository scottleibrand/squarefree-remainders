import PresetMenu
import PresetAnswer

/-! Uniform comparison for arbitrary menus, including total variation
for the first success in an arbitrary order. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {b₀ : ℕ} {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Forecast
open DigitLocal BinaryLayer.Switch SwapCounts
variable {B Z : ℕ} {η δ : ℝ}

variable {A : Finset ℕ} {R : Finset ℕ → Prop}

def first (r : ℕ → ℕ) (E : Option ℕ → Prop) (T : Finset ℕ) :=
  (T = ∅ ∧ E none) ∨
  ∃ n ∈ T, (∀ y ∈ T, r n ≤ r y) ∧ E (some (r n))

lemma first_short (non : A.Nonempty) (r : ℕ → ℕ) (E : Option ℕ → Prop) :
    short A (first r E) := by
  intro U sub
  by_cases e : U.Nonempty
  · obtain ⟨n,hn,z⟩ := exists_min_image U r e
    refine ⟨n,sub hn,?_⟩
    intro T h a
    have m := a hn
    constructor
    · rintro (⟨empty,-⟩ | ⟨i,hi,win,v⟩)
      · exact False.elim ((ne_empty_of_mem m) empty)
      · exact Or.inr ⟨i,h hi,fun j hj => (win _ m).trans (z _ hj),v⟩
    · rintro (⟨empty,-⟩ | ⟨i,hi,win,v⟩)
      · exact False.elim ((ne_empty_of_mem hn) empty)
      · rw [show r i = r n from le_antisymm (win _ hn) (z _ hi)] at v
        exact Or.inr ⟨n,m,fun j hj => z _ (h hj),v⟩
  obtain ⟨n,m⟩ := non
  refine ⟨n,m,?_⟩
  intro T h _
  rw [show T = U from Subset.antisymm h (by simpa only [not_nonempty_iff_eq_empty.mp e] using
    (empty_subset T))]

theorem none_short (non : A.Nonempty) : short A (fun U => U = ∅) := by
  intro U sub
  by_cases e : U.Nonempty
  · obtain ⟨n,m⟩ := e
    exact ⟨n,sub m,fun _ _ h => iff_of_false (ne_empty_of_mem (h m)) (ne_empty_of_mem m)⟩
  obtain ⟨n,m⟩ := non
  rw [not_nonempty_iff_eq_empty.mp e]
  exact ⟨n,m,fun _ h _ => iff_of_true (Subset.antisymm h (empty_subset _)) rfl⟩

def transfer (P : ℕ → ℕ → Prop) :=
  ∀ η : ℝ, 0 < η → ∃ W : ℕ, ∀ B ≥ W, ∃ J : ℕ,
    ∀ H (s A : Finset ℕ) (R : Finset ℕ → Prop), J ≤ H → P H s.card →
      (∀ n ∈ A, inside s n H) → short A R →
      |((actual s A R).card:ℝ) - size s * (((model B A R).card:ℝ)/modulus B)| ≤ η * size s

theorem any (caps : Switch.Caps) (sv : Window b₀ a) (ap : 0 < a) : transfer (dense b₀ a) := by
  intro η ep
  have dp : 0 < η/2 := by positivity
  obtain ⟨W,w⟩ := safe caps sv ap dp
  refine ⟨W,?_⟩
  intro B bw
  obtain ⟨L,u⟩ := w B bw
  obtain ⟨K,v⟩ := nonzero_sum (modulus_odd B) dp
  refine ⟨max L ((b₀+1)*a*K),?_⟩
  intro H s A R big freq ok cert
  obtain ⟨l,k⟩ := max_le_iff.mp big
  obtain ⟨g,e,d⟩ := track B ok cert
  have a1 := abs_le.mp ((compare d).trans (u _ _ g l freq e))
  have a2 := abs_le.mp (arbitrary s (model B A R) dp (v s (high a ap freq k)))
  unfold simulated at a1
  rw [abs_le]
  constructor <;> linarith only [a1,a2]

#print axioms first_short
#print axioms none_short
#print axioms any
end Forecast

end
end Preset
