import OrderCert
import MassRule
import Mathlib.FieldTheory.Finite.Basic

/-! Split the ordinary order sum from the term for Wieferich primes. -/
namespace ShiftGap.Orders
open Finset Real Rankin
noncomputable section
open scoped Classical

def ord (q : ℕ) := orderOf (2 : ZMod q)
def W (q : ℕ) := 2^(q-1) ≡ 1 [MOD q^2]
def base (q : ℕ) : ℝ := 1 / ((q:ℝ) * ord q)
def extra (q : ℕ) : ℝ := if W q then 1/(ord q:ℝ) else 0

lemma ord_iff {q k : ℕ} : ord q ∣ k ↔ 2^k ≡ 1 [MOD q] := by
  rw [ord,orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one]

lemma ord_dvd {q : ℕ} (h : Allowed q) : ord q ∣ q-1 := by
  apply ord_iff.mpr
  simpa [Nat.totient_prime h.1] using Nat.ModEq.pow_totient (coprime_two h)

lemma ord_pos {q : ℕ} (h : Allowed q) : 0 < ord q :=
  Nat.pos_of_dvd_of_pos (ord_dvd h) (by have := h.2;omega)

lemma divides {q : ℕ} : ord q ∣ period q :=
  ord_iff.mpr (Nat.ModEq.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
    (ord_iff.mp (dvd_refl (ord (q^2)))))

lemma ordinary {q : ℕ} (h : Allowed q) (no : ¬ W q) : q * ord q ∣ period q := by
  have cop : q.Coprime (ord q) := by
    apply Nat.Coprime.of_dvd_right (ord_dvd h)
    exact h.1.coprime_iff_not_dvd.mpr (fun div =>
      have pos := h.2
      have := Nat.le_of_dvd (by omega : 0 < q-1) div
      by omega)
  apply cop.mul_dvd_of_dvd_of_dvd _ divides
  by_contra nd
  have cp := (h.1.coprime_iff_not_dvd.mpr nd).symm
  have hm : period q ∣ q*(q-1) := by
    change ord (q^2) ∣ _
    apply ord_iff.mpr
    simpa [Nat.totient_prime_pow h.1 (by decide : 0 < 2)] using
      Nat.ModEq.pow_totient ((coprime_two h).pow_right 2)
  exact no (ord_iff.mp (cp.dvd_of_dvd_mul_left hm))

theorem majorant {q : ℕ} (h : Allowed q) : density q ≤ base q + extra q := by
  have op := ord_pos h
  have pp := (finOrder h).orderOf_pos
  have qp := h.1.pos
  by_cases ok : W q
  · rw [extra,ite_eq_left ok]
    apply le_add_of_nonneg_of_le (by unfold base;positivity)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_of_dvd pp divides)
  rw [extra,ite_eq_right ok,add_zero]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.le_of_dvd pp (ordinary h ok))

theorem weight_le {q : ℕ} (h : Allowed q) :
    base q ≤ weight q / (1000000000:ℝ) := by
  have he : 2^(ord q) % q = 1 :=
    (show 2^(ord q) % q = 1 % q from ord_iff.mp (dvd_refl _)).trans
      (Nat.mod_eq_of_lt h.1.one_lt)
  have le := seek_le he 127 1 (ord_pos h)
  have gt := seek_ge q 127 1
  have pr := h.1.pos
  have bound : 1000000000 ≤ weight q * (q * ord q) := by
    have l := Nat.lt_div_mul_add (a:=1000000000) (Nat.mul_pos pr (show 0 < seek q 127 1 from gt))
    rw [weight,ite_eq_left (Window.accepts h.1 h.2)]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q le))
    rw [add_mul,one_mul]
    exact l.le
  have op := ord_pos h
  rw [base,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast bound

theorem small_sum {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q ∧ q ≤ 4096) :
    ∑ q ∈ s, base q ≤ 8/25 := by
  have sub : s ⊆ Ioc 0 4096 := fun q hq =>
    mem_Ioc.mpr ⟨(hs q hq).1.1.pos,(hs q hq).2⟩
  have eq : total 12 0 = ∑ q ∈ Ioc 0 4096, weight q := by
    rw [sum_eq,show (2:ℕ)^12 = 4096 by decide]
    simp only [Nat.zero_add]
    rw [show Ioc 0 4096 = Ico (0+1) (4096+1) by ext i;simp;omega,
      ← sum_Ico_add' _ 0 4096 1,Nat.Ico_zero_eq_range]
  have bound := (sum_le_sum_of_subset (f:=weight) sub).trans (eq ▸ checked : _ ≤ 320000000)
  calc
    _ ≤ ∑ q ∈ s, (weight q:ℝ) / 1000000000 :=
      sum_le_sum (fun q hq => weight_le (hs q hq).1)
    _ = ((∑ q ∈ s, weight q:ℕ):ℝ) / 1000000000 := by simp only [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    _ ≤ (320000000:ℝ)/1000000000 := by gcongr;exact_mod_cast bound
    _ = _ := by norm_num

end
end ShiftGap.Orders
