import FibrePass

/-! A power saving for representability failures can be tested on one reduced class of a sufficiently distributed sample. The admissible exponents above 15/16 agree up to epsilon. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def improves (P : ℕ → Prop) := ∃ β : ℝ, β < 1 ∧ globalCount P β
def exponent (P : ℕ → Prop) (β : ℝ) := ∀ γ : ℝ, β < γ → globalCount P γ

lemma any (P : ℕ → Prop) (g : 1 ≤ β) : globalCount P β := by
  refine ⟨2,by norm_num,?_⟩
  intro X xp A up _
  have sub : A ⊆ range (X+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (up n hn))
  have le := card_le_card sub
  rw [card_range] at le
  have t : (X:ℝ) ≤ (X:ℝ)^β := (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast xp) g)
  have e : (A.card:ℝ) ≤ 2*X := by exact_mod_cast (show A.card ≤ 2*X by omega)
  linarith

lemma restrict_to (h : globalCount Law.Far.failure β) (S : ℕ → Prop) (c : ℕ) :
    globalCount (target S c) β := by
  obtain ⟨C,cp,b⟩ := h
  exact ⟨C,cp,fun X xp A up ok => b X xp A up (fun n hn => (ok n hn).2.2)⟩

theorem recover (hc : c.Coprime 36) (r : rich S) (h : globalCount (target S c) β)
    (sm : 15/16 < δ) (lt : β < δ) : globalCount Law.Far.failure δ := by
  rcases lt_or_ge δ 1 with ds|ds
  · exact (criterion (by linarith : 28/43 < δ)).mpr (pass hc r h (by linarith)
      (by linarith) (by linarith))
  exact any _ ds

theorem equivalence (hc : c.Coprime 36) (r : rich S) :
    saving ↔ improves (target S c) := by
  constructor
  · rintro ⟨β,sm,h⟩
    exact ⟨β,sm,restrict_to h S c⟩
  rintro ⟨β,sm,h⟩
  obtain ⟨γ,g,g'⟩ := exists_between (max_lt sm (by norm_num : (15:ℝ)/16 < 1))
  exact ⟨γ,g',recover hc r h (lt_of_le_of_lt (le_max_right ..) g)
    (lt_of_le_of_lt (le_max_left ..) g)⟩

theorem same_exponents (hc : c.Coprime 36) (r : rich S) (lo : 15/16 ≤ β) :
    exponent Law.Far.failure β ↔ exponent (target S c) β := by
  refine ⟨fun h γ lt => restrict_to (h γ lt) S c,?_⟩
  intro h γ lt
  obtain ⟨η,a,b⟩ := exists_between lt
  exact recover hc r (h η a) (lo.trans_lt lt) b

end
end ShiftGap.Price.Fibre
