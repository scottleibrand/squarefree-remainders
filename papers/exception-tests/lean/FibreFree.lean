import FibreSquare

/-! Fully internal check on squarefree inputs of the sparse transfer. Only an elementary progression estimate is needed for this version. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma fourth (mp : 0 < m) (dv : 36 ∣ m) (co : a.Coprime m)
    (le : 4*m*(1+X.sqrt) ≤ X) :
    (X:ℝ)/(4*m) ≤ (drawn Squarefree X m a).card := by
  let s := line X m a
  let bad := s.filter fun n => ¬Squarefree n
  have d : (bad.card:ℝ) ≤ X/(m:ℝ)*(1/2) + X.sqrt :=
    discarded mp dv co (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have e : (s.filter Squarefree) = drawn Squarefree X m a := by
    ext n
    simp only [s,line,drawn,mem_filter]
    tauto
  have v : (s.filter Squarefree).card + bad.card = s.card := card_filter_add_card_filter_not ..
  rw [e] at v
  have w : ((drawn Squarefree X m a).card:ℝ) + bad.card = s.card := by exact_mod_cast v
  have lo : (X:ℝ)/m-1 ≤ s.card := (line_bounds X a mp).1
  have lim : 1+(X.sqrt:ℝ) ≤ (X:ℝ)/(4*m) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact_mod_cast le)
  rw [mul_comm (4:ℝ),div_mul_eq_div_div] at lim ⊢
  linarith

lemma sizeable (dv : 36 ∣ m) (mp : 0 < m) (le : m^8 ≤ X) :
    4*m*(1+X.sqrt) ≤ X := by
  have hi := Nat.le_of_dvd mp dv
  have e : 8*m ≤ X.sqrt := by
    have w : (8*m)^2 ≤ X := by
      apply le_trans _ le
      rw [show m^8 = (m^3*m)^2 by ring]
      have u : 8 ≤ m^3 := (by decide : 8 ≤ 36^3).trans (Nat.pow_le_pow_left hi 3)
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ u) 2
    exact le_of_not_gt fun h => (Nat.sqrt_lt'.mp h).not_ge w
  have g := Nat.mul_le_mul_right X.sqrt e
  have b := Nat.sqrt_le X
  have k := Nat.mul_le_mul_left m (show 1 ≤ X.sqrt by omega)
  nlinarith only [g,b,k]

theorem rich_squarefree : rich Squarefree := by
  intro δ dp
  filter_upwards [large dp 4] with L h
  intro m a dv mp lim _ co
  apply le_trans _ (fourth mp dv co (sizeable dv mp lim))
  rw [size_sub,Nat.cast_pow,Nat.cast_ofNat,← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

theorem squarefree_test (hc : c.Coprime 36) :
    saving ↔ improves (target Squarefree c) := equivalence hc rich_squarefree

theorem squarefree_exponents (hc : c.Coprime 36) (g : 15/16 ≤ β) :
    exponent Law.Far.failure β ↔ exponent (target Squarefree c) β :=
  same_exponents hc rich_squarefree g

end
end ShiftGap.Price.Fibre
