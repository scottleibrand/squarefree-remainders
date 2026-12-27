import BoxSurvive
import Mathlib.Data.Nat.ChineseRemainder

namespace Protected
open Finset Real
noncomputable section

lemma split_mod {d : ℕ} (hd : d ≠ 0) :
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
  (Nat.prod_factorization_pow_eq_self hd).symm

lemma component (p : ℕ) {d : ℕ} (hd : d ≠ 0) : p^d.factorization p ∣ d := by
  by_cases h : p ∈ d.primeFactors
  · exact (dvd_prod_of_mem (fun p => p ^ d.factorization p) h).trans (dvd_of_eq (split_mod hd).symm)
  simp [d.factorization.notMem_support_iff.mp h]

lemma sub_past {n d : ℕ} (h : d < n) : d.primeFactors ⊆ past n := by
  intro p hp
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  exact in_past.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans_lt h,pr⟩

theorem match_iff {d : ℕ} (hd : d ≠ 0) {x y : ℕ} :
    x ≡ y [MOD d] ↔ ∀ p ∈ d.primeFactors, x ≡ y [MOD p^(d.factorization p)] := by
  refine ⟨fun h p _ => h.of_dvd (component p hd), fun h => ?_⟩
  suffices H : ∀ s ⊆ d.primeFactors, x ≡ y [MOD ∏ p ∈ s, p^d.factorization p] by
    have z := H d.primeFactors (Subset.refl _)
    rwa [←split_mod hd] at z
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p P np ih =>
    intro sub
    have pp := sub (mem_insert_self ..)
    have cop : (p^d.factorization p).Coprime (∏ q ∈ P, q^d.factorization q) := by
      apply Nat.Coprime.prod_right
      exact fun q hq => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors pp)
        (Nat.prime_of_mem_primeFactors (sub (mem_insert_of_mem hq)))).mpr
          (fun e => np (e ▸ hq))).pow _ _
    rw [prod_insert np,←Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨h p pp,ih (fun _ hi => sub (mem_insert_of_mem hi))⟩

theorem restore {A : ℕ → Axis} {n : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {x : Point}
    (g : good A n a F (past n) x) (nz : ∀ d ∈ F, 1 < d) (size : ∀ d ∈ F, d < n) :
    ∃ u : ℕ, (∀ p ∈ past n, clean (A p) p n u) ∧ ∀ d ∈ F, ¬u ≡ a d [MOD d] := by
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset x (fun p => p^n) (past n)
    (fun p hp => pow_ne_zero _ (in_past.mp hp).2.ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (in_past.mp hp).2 (in_past.mp hq).2).mpr ne).pow n n)
  refine ⟨u,fun p hp i hi => ?_,fun d hd h => ?_⟩
  · rw [digit_eq hi (hu p hp)]
    exact g.1 p hp i hi
  have ne : d ≠ 0 := by have := nz d hd; omega
  apply g.2 d hd (sub_past (size d hd))
  intro p hp
  exact (mod_down ((Nat.factorization_lt p ne).trans (size d hd)).le
    (hu p hp).symm).trans (h.of_dvd (component p ne))

theorem protected_integer {b : ℝ} (hb : Budget b) :
    ∃ X : ℝ, 0 < X ∧ ∀ (n : ℕ) (A : ℕ → Axis) (a : ℕ → ℕ) (F : Finset ℕ),
    (∀ p ∈ past n, Legal (A p) p) →
    (∀ d ∈ F, 1 < d) → (∀ d ∈ F, d < n) →
    (∀ d ∈ F, X + charge A b (past n) ≤ log d) →
    ∃ u : ℕ, (∀ p ∈ past n, clean (A p) p n u) ∧ ∀ d ∈ F, ¬u ≡ a d [MOD d] := by
  obtain ⟨X,hX,h⟩ := protected_product hb
  refine ⟨X,hX,fun n A a F valid nz size big => ?_⟩
  obtain ⟨x,hx⟩ := h n A a F valid nz size big
  exact restore hx nz size

#print axioms protected_integer
end
end Protected
