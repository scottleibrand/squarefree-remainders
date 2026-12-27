import FracIdeal

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

def index (I : Ideal R) := Nat.card (R ⧸ I)

/-- The upper estimate is only needed eventually and for integral cutoffs. -/
def Mertens (R : Type*) [CommRing R] :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ F : Finset (Ideal R),
    (∀ P ∈ F, Prime P ∧ index P ≤ q) →
      ∑ P ∈ F, (index P:ℝ)⁻¹ ≤ C + log (log q)

lemma extend [Infinite R] (u : Mertens R) : ∃ C : ℝ, upper R C := by
  obtain ⟨C,N,h⟩ := u
  let A := max N 2
  have inc {q : ℕ} (hq : 2 ≤ q) : log (log (2:ℝ)) ≤ log (log q) :=
    log_le_log (log_pos (by norm_num))
      (log_le_log (by norm_num) (by exact_mod_cast hq))
  refine ⟨C + log (log A) - log (log 2),?_⟩
  intro q hq F sub
  have v := h (max A q) ((le_max_left N 2).trans (le_max_left _ _)) F
    fun P hp => ⟨(sub P hp).1, (sub P hp).2.trans (le_max_right _ _)⟩
  change ∑ P ∈ F, (index P:ℝ)⁻¹ ≤ _
  apply v.trans
  rcases le_total A q with g|g
  · rw [max_eq_right g]
    linarith only [inc (le_max_right N 2)]
  rw [max_eq_left g]
  linarith only [inc hq]

/-- Exactly one weight for each distinct prime divisor, whatever its exponent. -/
def weight (β : ℝ) (I : Ideal R) :=
  ∏ P ∈ support I, (1 + (log (index P))^β/(index P:ℝ))

def cost (β : ℝ) (S : Finset ℕ) (I : ℕ → Ideal R) :=
  ∑ i ∈ S, weight β (I i) / (index (I i):ℝ)

def periodic (S : Finset ℕ) (I : ℕ → Ideal R) (r : ℕ → R) :=
  (Nat.card {b : R ⧸ S.inf I // escape S I r b}:ℝ) / (index (S.inf I):ℝ)

omit [IsDedekindDomain R] in
lemma trivial_family (I : ℕ → Ideal R) (r : ℕ → R) : periodic ∅ I r = 1 := by
  unfold periodic
  simp only [inf_empty,index]
  have : ∀ b : R ⧸ (⊤ : Ideal R), escape ∅ I r b := by simp [escape]
  simp
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := R ⧸ (⊤ : Ideal R)) _ _)⟩,⟨⟨0,this 0⟩⟩⟩

#print axioms extend
end
end Protected.IdealBound
