import FibreConsequence

/-! A prime lower bound with a different endpoint in each residue class. The input combines the two cases of Lemma 6.2 in Xylouris's Bonn dissertation. Keep this analytic theorem as a hypothesis. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def windowInput : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 2 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
  ∀ q a : ℕ, Q ≤ q → 0 < a → a < q → a.Coprime q →
    ∃ x : ℝ, (q:ℝ)^(211/50:ℝ) ≤ x ∧ x ≤ (q:ℝ)^5 ∧
      x^(1-ε) ≤ C * q.totient * log x * (drawn Nat.Prime ⌊x⌋₊ q a).card

def tenth (L : ℕ) := 2^(L/10-3)
def scales (L : ℕ) := (range (L+1)).filter fun k =>
  (tenth L)^3 ≤ 2^k ∧ size L (211/250) ≤ 32*(2:ℝ)^k

lemma tenth_pos (L : ℕ) : 0 < tenth L := by unfold tenth;positivity

lemma ten_cost (L : ℕ) : size L (1/10) ≤ 16*tenth L := by
  have e : 2^L ≤ (16*tenth L)^10 := by
    rw [tenth,show 16=(2:ℕ)^4 by decide,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : (2:ℝ)^L ≤ (16*(tenth L:ℝ))^10 := by exact_mod_cast e
  have z := rpow_le_rpow (by positivity) w (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← rpow_natCast (16*(tenth L:ℝ)) 10,
    ← rpow_mul (by positivity : (0:ℝ) ≤ 16*tenth L)] at z
  norm_num at z
  exact z

lemma fifth (L : ℕ) : (size L (1/5))^5 = (2:ℝ)^L := by
  rw [size_pow,show (1:ℝ)/5*↑(5:ℕ)=1 by norm_num,size,rpow_one]

lemma within (big : 30 ≤ L) : 36*(tenth L:ℝ)^2 ≤ size L (1/5) := by
  have a := Nat.pow_le_pow_left (by decide : 36 ≤ 2^6) 5
  have b : (36*(tenth L)^2)^5 ≤ 2^L := by
    rw [mul_pow,tenth,← pow_mul,← pow_mul]
    apply (Nat.mul_le_mul_right _ a).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! z
  have v := pow_lt_pow_left₀ z (size_pos ..).le (by decide : 5 ≠ 0)
  rw [fifth] at v
  exact (show (36*(tenth L:ℝ)^2)^5 ≤ (2:ℝ)^L by exact_mod_cast b).not_gt v

lemma amplify (big : 30 ≤ L) (mp : 0 < m) (hi : m ≤ 36*(tenth L)^2) :
    ∃ j : ℕ, (2^j*m:ℕ)^5 ≤ 2^L ∧ size L (1/5) ≤ 2*((2^j*m:ℕ):ℝ) := by
  have p : 0 < (m:ℝ) := by positivity
  have le : (m:ℝ) ≤ size L (1/5) :=
    (show (m:ℝ) ≤ 36*(tenth L:ℝ)^2 by exact_mod_cast hi).trans (within big)
  obtain ⟨j,l,r⟩ := exists_nat_pow_near ((one_le_div p).mpr le) (show (1:ℝ)<2 by norm_num)
  have t := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ p).mp l) 5
  rw [fifth] at t
  rw [pow_succ',div_lt_iff₀ p] at r
  refine ⟨j,by exact_mod_cast t,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact r.le.trans_eq (by ring)

lemma dyadic {x : ℝ} (xp : 1 ≤ x) (top : x ≤ (2:ℝ)^L) :
    ∃ k ≤ L, x ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 2*x := by
  have ex : ∃ k : ℕ, x ≤ (2:ℝ)^k := ⟨L,top⟩
  refine ⟨Nat.find ex,Nat.find_min' ex top,Nat.find_spec ex,?_⟩
  generalize e : Nat.find ex = k
  cases k with
  | zero => norm_num;linarith
  | succ k =>
    have z := not_le.mp (Nat.find_min ex (show k < Nat.find ex by omega))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left z.le (by norm_num)

end
end ShiftGap.Price.Fibre
