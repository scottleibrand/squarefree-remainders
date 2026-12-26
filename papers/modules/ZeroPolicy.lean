import ZeroStatement
import DyadicConclusion

/-! Translate only the new prime coordinates. The selection rule can read all older coordinates. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

def spare (B C : ℕ) := ∏ p ∈ primes C \ primes B, p^2

lemma same (B : ℕ) : PrimeLawStatement.period B = modulus B :=
  Terminal.product_eq B

lemma cop (B C : ℕ) : (modulus B).Coprime (spare B C) :=
  (diff_coprime B C).of_dvd_left (dvd_mul_left ..)

lemma combine (le : B ≤ C) : modulus C = modulus B * spare B C := by
  have sub : primes B ⊆ primes C := fun _ m =>
    prime_mem.mpr ⟨(prime_mem.mp m).1,(prime_mem.mp m).2.trans le⟩
  rw [mul_comm]
  exact (prod_sdiff sub).symm

def extra (B C y : ℕ) :=
  (Nat.chineseRemainder (cop B C) 0 (TerminalStatement.opposite C y)).val
def select (B C : ℕ) (f : ℕ → ℕ) (n : ℕ) := n + extra B C (f (n%modulus B))

lemma keep (B C : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    select B C f n ≡ n [MOD modulus B] := by
  have a (y : ℕ) : extra B C y ≡ 0 [MOD modulus B] :=
    (Nat.chineseRemainder (cop B C) 0 (TerminalStatement.opposite C y)).property.1
  exact (a _).add_left _

lemma fresh (le : B ≤ C) (f : ℕ → ℕ) (n : ℕ) :
    f (n%modulus B)+select B C f n ≡ n [MOD spare B C] := by
  let y := f (n%modulus B)
  have z : extra B C y ≡ TerminalStatement.opposite C y [MOD spare B C] :=
    (Nat.chineseRemainder (cop B C) 0 (TerminalStatement.opposite C y)).property.2
  have div : spare B C ∣ modulus C := by rw [combine le];exact dvd_mul_left ..
  have a := (z.add_left y).trans (Nat.ModEq.of_dvd div (Terminal.zero C y))
  rw [select,add_left_comm]
  exact a.add_left _

lemma inject (le : B ≤ C) (f : ℕ → ℕ)
    (eq : select B C f x ≡ select B C f y [MOD modulus C]) :
    x ≡ y [MOD modulus C] := by
  have m : x % modulus B = y % modulus B := (keep B C f x).symm.trans
    ((Nat.ModEq.of_dvd (modulus_dvd le) eq).trans (keep B C f y))
  rw [select,select,m] at eq
  exact Nat.ModEq.add_right_cancel' _ eq

def alarm (B C x : ℕ) := ∃ p > B, p ∈ PrimeLawStatement.roster C ∧ p^2 ∣ x

lemma swept (low : 2 ≤ B) (le : B ≤ C) (f : ℕ → ℕ) (n : ℕ)
    (lt : f (n%modulus B) < n) (pq : B < p) (pr : p.Prime) (pc : p ≤ C)
    (dv : p^2 ∣ n-f (n%modulus B)) :
    alarm B C (select B C f n) := by
  have a : p ∈ primes C \ primes B :=
    mem_sdiff.mpr ⟨prime_mem.mpr ⟨⟨pr,low.trans_lt pq⟩,pc⟩,
      fun h => pq.not_ge (prime_mem.mp h).2⟩
  have b : p^2 ∣ spare B C := dvd_prod_of_mem _ a
  have z := (Nat.ModEq.of_dvd b (fresh le f n)).trans
    ((Nat.modEq_iff_dvd' lt.le).mpr dv).symm
  refine ⟨p,pq,PrimeLaw.member.mpr ⟨low.trans_lt pq,pc,pr⟩,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact Nat.ModEq.add_left_cancel' (f (n%modulus B)) z

#print axioms inject
#print axioms swept

end
end NoHit
