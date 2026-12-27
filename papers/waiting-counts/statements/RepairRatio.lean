import RepairHoles

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}

structure Bank (P U A : Finset ℕ) (Y : ℝ) : Prop where
  sub : A ⊆ P
  room : U.card < A.card
  odd : ∀ p ∈ A, 2 < p
  price : ∀ p ∈ A, (p:ℝ) ≤ Y
  count : (A.card:ℝ) ≤ Y

lemma Bank.extend {Q : Finset ℕ} (v : Bank P U A Y) (h : P ⊆ Q) : Bank Q U A Y :=
  {v with sub := v.sub.trans h}

lemma average (w : Bank P U A Y) (v : Valid 2 f P)
    (tape : ∀ p ∈ P, ∀ e ∈ U, 2^e%(p^2) ∈ f p) (j k : ℕ) :
    ideal 2 f P (almost j U (k+1)) ≤
      (1+Y^4) * ideal 2 f P (almost j U k) := by
  let F := almost j U k
  let G (p : ℕ) : Test := fun D => ∑ e ∈ U, supplement j U k p e D
  let I := ideal 2 f P F
  have ip : 0 ≤ I := positive v fun D => (unit ..).1
  have yp := (Nat.cast_nonneg _).trans w.count
  have u : (U.card:ℝ) ≤ Y := (Nat.cast_le.mpr w.room.le).trans w.count
  have per (p) (hp : p ∈ A) : ideal 2 f P (G p) ≤ Y*(Y^2*I) := by
    unfold G
    rw [combine U (supplement j U k p)]
    calc
      _ ≤ ∑ _ ∈ U, Y^2*I := by
        apply sum_le_sum
        intro e he
        apply (bias (F:=F) v (w.sub hp) (tape p (w.sub hp) e he) (fun _ => (unit ..).1)).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (w.price p hp) 2) ip
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr
  apply le_trans (mono (F:=almost j U (k+1))
    (G:=fun D => F D + ∑ p ∈ A, G p D) v (fun D => pay w.room w.odd D k j))
  rw [add,combine A G]
  calc
    _ ≤ I + ∑ _ ∈ A, Y*(Y^2*I) := add_le_add le_rfl (sum_le_sum per)
    _ ≤ I + Y*(Y*(Y^2*I)) := by rw [sum_const,nsmul_eq_mul];gcongr;exact w.count
    _ = _ := by change _ = (1+Y^4)*I;ring

theorem ratio (w : Bank P U A Y) (v : Valid 2 f P)
    (tape : ∀ p ∈ P, ∀ e ∈ U, 2^e%(p^2) ∈ f p) (j k : ℕ) :
    ideal 2 f P (almost j U k) ≤ (1+Y^4)^k * ideal 2 f P (almost j U 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (average w v tape j k).trans
    rw [pow_succ' (1+Y^4) k,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

#print axioms ratio
end
end Repair
