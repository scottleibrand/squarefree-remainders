import PairLfunWeight

/-! In degree n ≥ 4, adding X^(n−1) preserves all three low
coefficients and translates the top coefficient by 1. The same
nontrivial scalar therefore fixes the entire coefficient sum. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P Q : (ZMod p)[X]} {n d : ℕ}
variable {ψ : AddChar (ZMod p) ℂ} {c b : ZMod p}

lemma shift_mem (high : 4 ≤ n) (hp : P ∈ monics (ZMod p) n) :
    P + X^(n-1) ∈ monics (ZMod p) n := by
  obtain ⟨mp,dp⟩ := mem_monics.mp hp
  have lt : ((X:(ZMod p)[X])^(n-1)).natDegree < P.natDegree := by
    rw [natDegree_X_pow,dp]
    omega
  exact mem_monics.mpr ⟨mp.add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans dp⟩

lemma shift_weight (high : 4 ≤ n) (hp : P ∈ monics (ZMod p) n)
    (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    weight ψ c b (P+X^(n-1)) = ψ (-c) * weight ψ c b P := by
  have low (i : ℕ) (small : i ≤ 2) : (P+X^(n-1)).coeff i = P.coeff i := by
    rw [coeff_add,coeff_X_pow,ite_eq_right (by omega),add_zero]
  have top : (P+X^(n-1)).nextCoeff = P.nextCoeff+1 := by
    simp [nextCoeff,(mem_monics.mp hp).2,(mem_monics.mp (shift_mem high hp)).2,
      show n ≠ 0 by omega,coeff_add,coeff_X_pow]
  have sc : score c b (P+X^(n-1)) = -c + score c b P := by
    unfold score second
    rw [top,low 0 (by decide),low 1 (by decide),low 2 (by decide)]
    ring
  rw [weight,weight,low 0 (by decide),sc,AddChar.map_add_eq_mul]
  split <;> simp

theorem coeffL_cut (pr : ψ.IsPrimitive) (cn : c ≠ 0) (b : ZMod p) (n : ℕ)
    (high : 4 ≤ n) : coeffL ψ c b n = 0 := by
  let M := monics (ZMod p) n
  let T : (ZMod p)[X] → (ZMod p)[X] := fun P => P+X^(n-1)
  have inj : Set.InjOn T ↑M := fun _ _ _ _ e => add_right_cancel e
  have sub : M.image T ⊆ M := by
    intro Q hq
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hq
    exact shift_mem high hp
  have perm := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have e : ψ (-c) * coeffL ψ c b n = coeffL ψ c b n := by
    calc
      _ = ∑ P ∈ M, weight ψ c b (T P) := by
        rw [coeffL,mul_sum]
        exact sum_congr rfl (fun _ hp => (shift_weight high hp ψ c b).symm)
      _ = ∑ P ∈ M.image T, weight ψ c b P := (sum_image inj).symm
      _ = _ := by rw [perm]; rfl
  by_contra nz
  have bad : ψ (-c) = 1 := mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  exact neg_ne_zero.mpr cn ((pr.zmod_char_eq_one_iff p _).mp bad)

#print axioms coeffL_cut
end
end PairLfun
