import FibreMoment

/-! Use the range m^8 ≤ X for classes with modulus 36 times the square of the blocking product. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def cutoff (L : ℕ) := 2^(L/16-3)

lemma positive (L : ℕ) : 0 < cutoff L := by unfold cutoff; positivity

lemma inside (big : 48 ≤ L) : (36*(cutoff L)^2)^8 ≤ 2^L := by
  have a := Nat.pow_le_pow_left (by decide : 36 ≤ 2^6) 8
  rw [mul_pow,cutoff,← pow_mul,← pow_mul]
  apply (Nat.mul_le_mul_right _ a).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma outside (L : ℕ) : 2^L ≤ (16*cutoff L)^16 := by
  rw [cutoff,show 16=(2:ℕ)^4 by decide,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma cut_cost (dp : 0 ≤ δ) (L : ℕ) :
    size L δ ≤ (16:ℝ)^(16*δ)*(cutoff L:ℝ)^(16*δ) := by
  have e : (2:ℝ)^L ≤ (16*(cutoff L:ℝ))^16 := by exact_mod_cast outside L
  have a := rpow_le_rpow (by positivity) e dp
  rw [← rpow_natCast (16*(cutoff L:ℝ)) 16,← Real.rpow_mul (by positivity : (0:ℝ) ≤ 16*cutoff L),
    Real.mul_rpow (by norm_num) (by positivity)] at a
  push_cast at a
  exact a

theorem drop (hc : c.Coprime 36) (dp : 0 < δ) (ds : δ < 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℕ,
      α (L+6) ≤ 432*mass c L (cutoff L) + D/size L δ := by
  obtain ⟨C,cp,f⟩ := density hc (show 0 < 1-16*δ by linarith) (by linarith)
  refine ⟨C*16^(16*δ),by positivity,fun L => ?_⟩
  have h := f L (cutoff L) (positive L)
  rw [sub_sub_cancel] at h
  apply h.trans
  apply add_le_add_right
  exact (div_le_div_iff₀ (by have := positive L; positivity) (size_pos ..)).mpr
    ((mul_le_mul_of_nonneg_left (cut_cost dp.le L) cp.le).trans_eq (by ring))

end
end ShiftGap.Price.Fibre
