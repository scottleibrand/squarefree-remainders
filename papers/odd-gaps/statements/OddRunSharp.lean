import OddRunMixed
import OddRunExamples

/-! Equality examples. The first a slots can have ceilings 1 through a.
All other periods are odd. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {A B C P T : ℕ}

lemma binary (x a : ℕ) (h : ∀ i < a, ¬x ≡ 2^i [MOD 2^(i+1)]) : 2^a ∣ x := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨t,eq⟩ := ih (fun i hi => h i (by omega))
    have dv : 2 ∣ t := by
      by_contra b
      have z : t ≡ 1 [MOD 2] := by unfold Nat.ModEq;omega
      apply h a (by omega)
      rw [eq,pow_succ]
      simpa only [mul_one] using z.mul_left' (2^a)
    rw [eq,pow_succ]
    exact Nat.mul_dvd_mul_left _ dv

theorem sharp (a s : ℕ) :
    ∃ m b, witness (a+s) (2^a*width s) m b ∧
      (∀ i < a, m i=2^(i+1)) ∧ (∀ i, a ≤ i → i < a+s → ¬2 ∣ m i) := by
  obtain ⟨m,c,⟨pos,miss,full⟩,od⟩ := oddExample_width s
  let d (i : ℕ) := if i < a then 2^(i+1) else m (i-a)
  let b' (i : ℕ) := if i < a then 2^i else 2^a*c (i-a)
  refine ⟨d,b',⟨?_,?_,?_⟩,fun i h => by simp [d,h],?_⟩
  · intro i hi
    rw [mem_range] at hi
    unfold d
    split
    · positivity
    exact pos _ (mem_range.mpr (by omega))
  · intro i hi hit
    rw [mem_range] at hi
    unfold d b' at hit
    split at hit
    · have z : 2^i < 2^(i+1) := by
        rw [pow_succ]
        have hp : 0<2^i := by positivity
        omega
      unfold Nat.ModEq at hit
      rw [Nat.zero_mod,Nat.mod_eq_of_lt z] at hit
      exact (by positivity : 0<2^i).ne hit
    have h : i-a ∈ range s := mem_range.mpr (by omega)
    have g := ((Nat.prime_two.coprime_iff_not_dvd.mpr (od _ h)).pow_left a).symm
    exact miss _ h (Nat.ModEq.cancel_left_of_coprime g (by simpa only [mul_zero] using hit))
  · intro x hx small
    by_cases ok : ∀ i < a, ¬x ≡ 2^i [MOD 2^(i+1)]
    · obtain ⟨t,rfl⟩ := binary x a ok
      have l : t < width s := Nat.lt_of_mul_lt_mul_left small
      have p : 0 < t := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
      obtain ⟨j,hj,good⟩ := full t p l
      rw [mem_range] at hj
      refine ⟨a+j,mem_range.mpr (by omega),?_⟩
      simpa [d,b',Nat.not_lt.mpr (Nat.le_add_right a j)] using
        (show 2^a*t ≡ 2^a*c j [MOD m j] from good.mul_left (2^a))
    push Not at ok
    obtain ⟨i,hi,e⟩ := ok
    exact ⟨i,mem_range.mpr (by omega),by simpa [d,b',hi] using e⟩
  intro i lo hi
  simpa [d,not_lt.mpr lo] using (od (i-a) (mem_range.mpr (by omega)))

#print axioms sharp
end OddRun
