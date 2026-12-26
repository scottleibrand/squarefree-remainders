import WeightOdd

/-! The odd part and the twice-odd part obey the same law. Their sizes
are different, and that difference gives a quadratic in the digit density. -/
namespace WeightCounts
open Finset WeightStatement Real
open scoped Classical
noncomputable section
variable {L H k : ℕ} {η : ℝ}

lemma two_parts (ep : 0 < η) :
    ∃ J : ℕ, 0 < J ∧ ∀ L k : ℕ, J ≤ L → L ≤ 9*k → 9*k ≤ 8*L →
      0 < possible L k ∧
      |(successes L k:ℝ) - (possible L k:ℝ)*(8/π^2)| ≤ η*possible L k := by
  obtain ⟨K,_,bound⟩ := odd_approx ep
  refine ⟨K+9216,by omega,?_⟩
  intro L k big lo hi
  obtain ⟨H,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ L by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [possible_count,success_eq,paired BinaryLayer.square]
  refine ⟨lt_of_lt_of_le (Nat.choose_pos (show j ≤ H+1 by omega)) (Nat.le_add_right ..),?_⟩
  have a := bound (H+1) j (by omega) (by omega) (by omega)
  have b := bound H j (by omega) (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_add,add_mul,mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add a b)

theorem prediction : finitePrediction := by
  intro η ep
  obtain ⟨J,jp,bound⟩ := two_parts ep
  refine ⟨J,jp,?_⟩
  intro L k big lo hi
  obtain ⟨p,e⟩ := bound L k big lo hi
  have d : 0 < (possible L k:ℝ) := by positivity
  refine ⟨p,?_⟩
  rw [div_sub' d.ne',abs_div,abs_of_pos d,div_le_iff₀ d]
  exact e

lemma exact_ratio (big : 2 ≤ L) (room : k+1 ≤ L) :
    let t := (k:ℝ)/L
    (possible L k:ℝ)/(L.choose k) = 2*t - t^2 + t*(1-t)/((L:ℝ)-1) := by
  obtain ⟨H,rfl⟩ := Nat.exists_eq_add_of_le' big
  have x := Nat.choose_mul_succ_eq H k
  have y := Nat.choose_mul_succ_eq (H+1) k
  have eq : H.choose k * (H+1) * (H+2) = (H+2).choose k * (H+2-k) * (H+1-k) := by
    rw [x,mul_right_comm]
    exact congrArg (· * (H+1-k)) y
  have e := congrArg (Nat.cast : ℕ → ℝ) eq
  simp only [Nat.cast_mul,Nat.cast_sub (show k ≤ H+1 by omega),
    Nat.cast_sub (show k ≤ H+2 by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at e
  have cp : 0 < ((H+2).choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp : (0:ℝ) < H+2-1 := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  dsimp
  rw [(exact (H+2) k).2 big,Nat.add_sub_cancel,Nat.cast_sub (Nat.choose_le_choose _ (by omega))]
  push_cast
  field_simp
  linear_combination -((H:ℝ)+2)*e

#print axioms prediction
#print axioms exact_ratio
end
end WeightCounts
