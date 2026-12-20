import PrimeDensity
import GapEscape
import PowerSieve

/-! Property Q for kth-power-free translates. The modulus at a prime p is
p^k. The shift and the translating integer are both positive. -/
namespace Translate
open Finset PowerSieve
open scoped Classical
noncomputable section

def Q (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ N : ℕ, ∃ n > N, ∀ a ∈ A, a < n → Free k (n+a)

def Admissible (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ a ∈ A, ¬ a ≡ b [MOD p^k]

def moduli (k : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p^k

abbrev Primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

variable {s : Finset ℕ} {k : ℕ}

lemma modpos (k : ℕ) (hs : Primes s) : 0 < moduli k s :=
  prod_pos (fun p hp => Nat.pow_pos (hs p hp).pos)

lemma cop (k : ℕ) (hs : Primes s) {q : ℕ} (pr : q.Prime) (fresh : q ∉ s) :
    Nat.Coprime (moduli k s) (q^k) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  exact fun p hp => ((Nat.coprime_primes pr (hs p hp)).mpr (fun e => fresh (e ▸ hp))).pow k k

lemma crt (k : ℕ) (hs : Primes s) (r : ℕ → ℕ) :
    ∃ a, ∀ p ∈ s, a ≡ r p [MOD p^k] := by
  obtain ⟨a,h⟩ := Nat.chineseRemainderOfFinset r (fun p => p^k) s
    (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr ne).pow k k)
  exact ⟨a,h⟩

lemma inherit {x y : ℕ} (eq : x ≡ y [MOD moduli k s]) {p : ℕ} (hp : p ∈ s) :
    x ≡ y [MOD p^k] := eq.of_dvd (dvd_prod_of_mem (fun q => q^k) hp)

lemma pile (hs : Primes s) {n : ℕ} (h : ∀ p ∈ s, p^k ∣ n) : moduli k s ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [moduli]
  | @insert p s out ih =>
    have ps : Primes s := fun q hq => hs q (mem_insert_of_mem hq)
    have c := cop k ps (hs p (mem_insert_self ..)) out
    rw [moduli,prod_insert out,mul_comm]
    exact c.mul_dvd_of_dvd_of_dvd (ih ps (fun q hq => h q (mem_insert_of_mem hq)))
      (h p (mem_insert_self ..))

lemma prime_small {p n X : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (pos : 0 < n) (div : p^k ∣ n) (upper : n ≤ X) : p ≤ Nat.sqrt X := by
  apply Nat.le_sqrt.mpr
  rw [← pow_two]
  exact (Nat.pow_le_pow_right hp.pos hk).trans ((Nat.le_of_dvd pos div).trans upper)

lemma two_tail {S : Finset ℕ} (hs : Primes S) :
    ∑ q ∈ S, ShiftGap.wt q ≤ 3/4 := by
  let M := ∑ q ∈ S, q
  have sub : S ⊆ insert 2 (Ioc 2 M) := by
    intro q hq
    have q2 := (hs q hq).two_le
    have m : q ≤ M := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
    exact mem_insert.mpr ((eq_or_lt_of_le q2).imp Eq.symm (fun h => mem_Ioc.mpr ⟨h,m⟩))
  apply (sum_le_sum_of_subset_of_nonneg sub (by intros;unfold ShiftGap.wt;positivity)).trans
  rw [sum_insert (by simp)]
  have h := ShiftGap.tail 2 M (by decide)
  norm_num [ShiftGap.wt] at h ⊢
  linarith

lemma upper_ap (N b z : ℕ) {D : ℕ} (dp : 0 < D) :
    ((WeightedGap.ap b N D z).card:ℝ) ≤ N/(D:ℝ)+1 :=
  (WeightedGap.apBounds b N D z dp).2

lemma ap_refine {D d z r : ℕ} (h : D.Coprime d) :
    ∃ a, ∀ n, (n ≡ z [MOD D] ∧ n ≡ r [MOD d]) ↔ n ≡ a [MOD D*d] := by
  obtain ⟨a,hz,hr⟩ := Nat.chineseRemainder h z r
  refine ⟨a,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun e => ⟨e.1.trans hz.symm,e.2.trans hr.symm⟩,
    fun e => ⟨e.1.trans hz,e.2.trans hr⟩⟩

end
end Translate
