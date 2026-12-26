import LayerParity
import LayerRelative

namespace BinaryLayer
open Finset
open scoped Classical
noncomputable section
variable {n m k H : ℕ}

def core (n : ℕ) := if Odd n then n else if 4 ∣ n then n/2-1 else n/2
def free (k n : ℕ) := if 4 ∣ n then k-1 else k

theorem reduce {P : ℕ → Prop} (ok : compatible P) (np : 0 < n) (kp : 0 < k) :
    Odd (core n) ∧ core n ≤ n ∧ n ≤ 4*core n ∧
    (passes P k n).card = (passes P (free k n) (core n)).card := by
  have odd : Odd (core n) := by simp only [core,Nat.odd_iff];split_ifs <;> omega
  refine ⟨odd,by simp only [core,Nat.odd_iff];split_ifs <;> omega,by simp only [core,Nat.odd_iff];split_ifs <;> omega,?_⟩
  by_cases h : Odd n
  · have hn : ¬ 4 ∣ n := by rw [Nat.odd_iff] at h;omega
    simp [core,free,h,hn]
  by_cases d : 4 ∣ n
  · have e : 2*core n+2*1=n := by unfold core;rw [ite_eq_right h,ite_eq_left d];omega
    have p := parity ok odd (show 1 ≤ 1 from le_rfl) (k-1)
    rw [e,Nat.sub_add_cancel kp] at p
    rwa [free,ite_eq_left d]
  have e : 2*core n+2*0=n := by
    unfold core
    rw [ite_eq_right h,ite_eq_right d]
    rw [Nat.odd_iff] at h
    omega
  have p := parity ok odd (show 0 ≤ 1 by decide) k
  rw [e,Nat.add_zero] at p
  rwa [free,ite_eq_right d]

lemma passes_test (P : ℕ → Prop) (k m : ℕ) (s : Finset ℕ) :
    s ∈ passes P k m ↔ s ∈ viable (Nat.log 2 m) k m ∧ P (m-value s) := mem_filter

theorem possible_count (odd : Odd m) (k : ℕ) :
    passes (fun r => ¬4 ∣ r) k m = viable (Nat.log 2 m) k m := by
  ext s
  rw [passes_test]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨mem,lt⟩ := mem_filter.mp h
  have o := Nat.odd_iff.mp (Nat.Odd.sub_even lt.le odd (even_value s (layer_mem.mp mem).1))
  omega

set_option maxRecDepth 8000 in
theorem ninth_block : Block 4608 510 2305 := by
  refine ⟨by decide,by decide,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos 510)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  decide +kernel

lemma ninth_room (hi : 9216 ≤ H) (lo : H ≤ 9*k) (up : 9*k ≤ 8*H)
    {h j : ℕ} (h1 : h ≤ H) (h2 : H ≤ h+2) (j1 : j ≤ k) (j2 : k ≤ j+1) :
    interior 4608 510 h j := by
  unfold interior
  constructor <;> omega

#print axioms reduce
#print axioms ninth_block
end
end BinaryLayer
