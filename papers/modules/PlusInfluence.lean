import PlusIncidence

namespace PlusRow
open Finset BinaryLayer Spread Real Representation
open scoped Classical
noncomputable section
variable {B H n k j m : ℕ} {δ η : ℝ}

lemma missing (low : 2^H ≤ n) (le : k+j < H) (room : 2*(j:ℝ) ≤ η*((H:ℝ)-k-j)) :
    let V := viable H k n
    let F := viable H (k+j) n
    size V * (H-k).choose j - incidence F V ≤ η * (size V * (H-k).choose j) := by
  have eq : (H.choose (k+j):ℝ)*((k+j).choose j:ℝ) =
      (H.choose k:ℝ)*((H-k).choose j:ℝ) := by
    have a := Nat.choose_mul (n:=H) (show k ≤ k+j by omega)
    rw [Nat.add_sub_cancel_left, Nat.choose_symm_of_eq_add (show k+j=k+j from rfl)] at a
    exact_mod_cast a
  obtain ⟨a,b⟩ := Boundary.many low le.le
  have p : 0 < (H:ℝ)-k-j :=
    sub_pos.mpr (lt_sub_iff_add_lt.mpr (by exact_mod_cast (show j+k < H by omega)))
  have c : Boundary.share H k n - Boundary.share H (k+j) n ≤ η*Boundary.share H k n := by
    apply le_of_mul_le_mul_right _ p
    exact b.trans ((mul_le_mul_of_nonneg_right room (Boundary.share_nn ..)).trans_eq (by ring))
  have d := mul_le_mul_of_nonneg_right c
    (show (0:ℝ) ≤ (H.choose k:ℝ)*(H-k).choose j by positivity)
  dsimp only
  rw [all_incidence,size,size,← Boundary.scaled (by omega : k ≤ H) n,← Boundary.scaled le.le n,
    mul_assoc,mul_assoc,eq]
  rw [sub_mul,mul_assoc η] at d
  exact d

def near (B : ℕ) (δ η : ℝ) (H m : ℕ) :=
  ∀ y, Odd y → y ≤ 2^(H+1) → ¬unusual B δ H m y →
    |total H (m+1) (win y) - (8/π^2)*(H:ℝ)^(m+1)| ≤ η*(H:ℝ)^(m+1)

lemma single (odd : Odd n) (up : n < 2^(H+1)) (hp : 0 < H)
    (ep : 0 < η) (small : η ≤ 1/2) (ok : near B δ η H m)
    (cap : ((m+1:ℕ):ℝ)*((H:ℝ)-k) ≤ η*H) (s : Finset ℕ)
    (hs : s ∈ viable H (k+(m+1)) n) :
    |size ((good H k n).filter (· ⊆ s)) - (8/π^2)*((k+(m+1)).choose (m+1):ℝ)| ≤
    (4*η + flag (marked B δ H m n s)) * (k+(m+1)).choose (m+1) := by
  obtain ⟨mem,lt⟩ := mem_filter.mp hs
  obtain ⟨sub,len⟩ := layer_mem.mp mem
  rw [wins_incidence hs,← len]
  by_cases bad : marked B δ H m n s
  · rw [yes bad]
    have l : 0 ≤ size (subs (m+1) (n-value s) s) := size_nonneg _
    have u : size (subs (m+1) (n-value s) s) ≤ (s.card.choose (m+1):ℝ) := by
      rw [size,Nat.cast_le,← card_powersetCard]
      exact card_filter_le ..
    have z : 0 ≤ (s.card.choose (m+1):ℝ) := by positivity
    obtain ⟨p,q⟩ := PowerCounts.constant_unit
    rw [abs_le]
    constructor <;> linarith only [l,u,mul_nonneg p z,mul_le_of_le_one_left z q,mul_nonneg ep.le z]
  rw [no bad,add_zero]
  exact distinct hp small ep cap sub len (ok _
    (Nat.Odd.sub_even lt.le odd (even_value s sub)) ((Nat.sub_le ..).trans up.le)
    (fun e => bad ⟨lt,e⟩))

#print axioms missing
#print axioms single
end
end PlusRow
