import RepairSize

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

/-- Uniform for any bounded test of the small-prime records. Initial
progression of step d². Dependence on d is summable. -/
def Uniform (X η C : ℝ) :=
  ∀ (P : Finset ℕ) (f : Masks) (F : Test) (b N d z : ℕ),
    (N:ℝ) ≤ X → 0 < d → (d:ℝ) ≤ √X →
    (∀ p ∈ P, (p:ℝ) ≤ X^η) → (∀ p ∈ P, d.Coprime p) →
    Valid 2 f P → (∀ p ∈ P, ((f p).card:ℝ) ≤ C*log X) → Bounded F 1 →
    |Law.total 2 f P b (ap b N (d^2) z) F - N/(d:ℝ)^2*ideal 2 f P F| ≤
      3*(√X*X^(3*η))/(d:ℝ)^(1+η)

theorem progressions (ep : 0 < η) (eu : η ≤ 1/2) (cp : 0 < C) :
    ∀ᶠ X : ℝ in atTop, Uniform X η C := by
  filter_upwards [eventually_ge_atTop 1,cheap ep eu cp] with X xp budget
  intro P f F b N d z nx dp du sz cop v cap h
  have fund := scaled xp nx ep (by linarith : η ≤ 1)
  have x := zero_lt_one.trans_le xp
  have dt : d ≤ ⌊√X*X^η⌋₊ := Nat.le_floor (du.trans
    (le_mul_of_one_le_right (by positivity) (one_le_rpow xp ep.le)))
  have fit (p) (hp : p ∈ P) : ⌊√X⌋₊*p ≤ ⌊√X*X^η⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.floor_le (by positivity)) (sz p hp) (by positivity) (by positivity)
  apply le_trans (tree (b:=b) (z:=z) fund h v dp dt fit cop rfl)
  rw [one_mul,charge,mul_assoc,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (budget _ _ cap) (by positivity)).trans (priced xp ep eu))
    (by positivity)) (by positivity)

lemma Uniform.plain (hw : Uniform X η C) (xp : 1 ≤ X) (nx : (N:ℝ) ≤ X)
    (sz : ∀ p ∈ P, (p:ℝ) ≤ X^η) (v : Valid 2 f P)
    (cap : ∀ p ∈ P, ((f p).card:ℝ) ≤ C*log X) (h : Bounded F 1) (b : ℕ) :
    |Law.total 2 f P b (range N) F - N*ideal 2 f P F| ≤ 3*(√X*X^(3*η)) := by
  have u : ((1:ℕ):ℝ) ≤ √X := by simpa using Real.sqrt_le_sqrt xp
  have e : ap b N 1 0 = range N := by ext i;simp [ap,Nat.ModEq,Nat.mod_one]
  simpa only [e,Nat.cast_one,one_pow,one_rpow,div_one] using
    hw P f F b N 1 0 nx (by decide) u sz (fun _ _ => Nat.coprime_one_left _) v cap h

#print axioms progressions
#print axioms Uniform.plain
end
end Repair
