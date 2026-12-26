import ScreenPrefix

namespace Screen
open Finset Spread BinaryLayer Representation PowerCounts
open scoped Classical
noncomputable section
variable {h B k j r R n : ℕ} {δ η : ℝ}

lemma lower (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = h)
    (jp : 0 < j) (lo : j ≤ k) (half : 2*k ≤ h) (few : ¬frequent (poor B j δ) δ n) :
    size (large B h k n) ≤ 4*δ*(2:ℝ)^j*size (viable h k n) := by
  let a := k-j
  have split : a+j=k := Nat.sub_add_cancel lo
  have fr := all_prefixes dp odd eq (show a ≤ h by omega) few
  have cost := JointCounts.amplification (r:=a) (j:=j) (H:=h) (c:=2) (by omega)
  rw [split] at fr cost
  have t := (subtract B h k n).trans
    (fr.trans (mul_le_mul_of_nonneg_left cost (by positivity)))
  unfold PowerCounts.volume at t
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_ofNat] at t
  have e : (h.choose k:ℝ) ≤ 2*size (viable h k n) := by
    unfold size
    exact_mod_cast plenty (c:=2) (k:=k) (by omega)
      (eq ▸ Nat.pow_log_le_self 2 odd.pos.ne' : 2^h ≤ n) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (k.factorial:ℝ) by positivity)
  have d := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*δ*(2:ℝ)^j*k.factorial)
  linarith only [d,t]

lemma choose_R (dp : 0 < δ) : ∃ R : ℕ, 0 < R ∧ 1/(R:ℝ) ≤ δ := by
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ)
  have rp : 0 < (R:ℝ) := (by positivity : 0 < 1/δ).trans hR
  refine ⟨R,by exact_mod_cast rp,?_⟩
  rw [div_le_iff₀ rp,mul_comm]
  exact (div_lt_iff₀ dp).mp hR |>.le

def lowError (B j : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k ≥ j, let h := Nat.log 2 n
    2*k ≤ h ∧ η*size (viable h k n) < size (large B h k n)

theorem low_uniform : ∃ j : ℕ, 0 < j ∧ ∀ η : ℝ, 0 < η →
    ∃ B₀ : ℕ, ∀ B ≥ B₀, negligible (lowError B j η) := by
  obtain ⟨r,pos,t⟩ := tails
  refine ⟨r+1,by omega,?_⟩
  intro η ep
  let δ := η/(4*11*(2:ℝ)^(r+1))
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨R,rp,sm⟩ := choose_R dp
  obtain ⟨D,tail⟩ := t δ dp
  refine ⟨max 2 D,?_⟩
  intro B ge
  have x := poor_few (tail B (by omega)) (by omega) rp sm dp pos
  have b := PowerCounts.sparse x (show 0 < 11*δ by positivity)
  refine negligible_mono b ?_
  rintro n ⟨odd,k,hk,half,bad⟩
  by_contra small
  have a := lower (by positivity : 0 < 11*δ) odd rfl (by omega) hk half small
  rw [show 4*(11*δ)*(2:ℝ)^(r+1)=η by unfold δ;field_simp] at a
  exact bad.not_ge a

#print axioms low_uniform
end
end Screen
