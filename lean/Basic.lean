import Rare
namespace Sieve
namespace Certify
def Good (k n : ℕ) := ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ 2^i < n ∧ Squarefree (n - 2^i)
end Certify
namespace PrimeCert
def Good (k n : ℕ) := Nat.Prime n → ∃ i : ℕ, i ≤ k ∧ 2^i < n ∧ Squarefree (n - 2^i)
end PrimeCert

def Safe (P : ℕ → Prop) (xs : List ℕ) := ∀ n ∈ xs, P n
theorem join {P : ℕ → Prop} {a b : List ℕ} (l : Safe P a) (r : Safe P b) : Safe P (a ++ b) := by
  intro n hn
  rcases List.mem_append.mp hn with h|h
  · exact l n h
  · exact r n h

theorem cons {P : ℕ → Prop} {a : ℕ} {b : List ℕ} (l : P a) (r : Safe P b) : Safe P (a :: b) := by
  intro n hn
  rcases List.mem_cons.mp hn with h|h
  · exact h.symm ▸ l
  · exact r n h

theorem nil {P : ℕ → Prop} : Safe P [] := by simp [Safe]

theorem composite {n : ℕ} (d : ℕ) (h : 1 < d ∧ d < n ∧ d ∣ n) : PrimeCert.Good 11 n := by
  intro hp
  have v := (Nat.dvd_prime hp).mp h.2.2
  omega

namespace Small
def test (n e : ℕ) : Bool :=
  decide (2^e < n) && (n - 2^e).minSqFac.isNone

theorem test_ok (n e : ℕ) (h : test n e = true) : 2^e < n ∧ Squarefree (n - 2^e) := by
  simpa [test, Nat.squarefree_iff_minSqFac] using h

def check (n : ℕ) (l : List ℕ) := l.any (test n)
def batch (lo len : ℕ) (l : List ℕ) : Bool :=
  (List.range len).all (fun j => check (2*(lo+j)+3) l)

theorem within (lo len : ℕ) (h : batch lo len (List.range' 1 14) = true)
    (i : ℕ) (hi : lo ≤ i) (hj : i < lo + len) : Certify.Good 14 (2*i+3) := by
  have hs := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(i-lo)=i by omega] at hs
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp hs
  simp [List.mem_range'] at he
  exact ⟨e,by omega,by omega,test_ok _ _ ht⟩

theorem small7 {n : ℕ} (hr : n%36=7) (le : n ≤ 2048) : PrimeCert.Good 11 n := by
  have h : (List.range 57).all (fun i => check (36*i+7) (List.range 12)) = true := by decide +kernel
  have hs := List.all_eq_true.mp h (n/36) (List.mem_range.mpr (by omega))
  rw [show 36*(n/36)+7=n by omega] at hs
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp hs
  exact fun _ => ⟨e, Nat.le_of_lt_succ (List.mem_range.mp he),test_ok _ _ ht⟩
end Small
end Sieve
