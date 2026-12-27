import DefectBudget

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

variable {n m u v : ℕ}

lemma rad_le (hp : 0 < n) : radicalLog n ≤ log n := by
  have v : (∏ p ∈ n.primeFactors, (p:ℝ)) ≤ n :=
    by simpa using Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd n))
  have p (r : ℕ) (hr : r ∈ n.primeFactors) : (0:ℝ) < r :=
    Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hr)
  rw [radicalLog,weight,←log_prod (fun r hr => (p _ hr).ne')]
  exact log_le_log (prod_pos p) v

lemma rad_square (hp : 0 < n) (up : 0 < u) (fac : u^2 ∣ n) :
    radicalLog n + log u ≤ log n := by
  obtain ⟨v,rfl⟩ := fac
  have vp : 0 < v := Nat.pos_of_mul_pos_left hp
  have a : radicalLog (u^2*v) = radicalLog (u*v) := by
    unfold radicalLog
    rw [Nat.primeFactors_mul (pow_ne_zero _ up.ne') vp.ne', Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      Nat.primeFactors_mul up.ne' vp.ne']
  rw [a,show u^2*v = u*v*u by ring,Nat.cast_mul (u*v),log_mul (by positivity) (by positivity)]
  exact add_le_add (rad_le (by positivity)) le_rfl

lemma support_sub {S : Finset ℕ} (hn : (m+n).primeFactors ⊆ S) :
    support m n \ S ⊆ m.primeFactors ∪ n.primeFactors := by
  intro p hp
  obtain ⟨hi,no⟩ := mem_sdiff.mp hp
  exact (mem_union.mp hi).resolve_right (fun h => no (hn h))

lemma support_rem {S : Finset ℕ} (hn : (m+n).primeFactors ⊆ S) (hm : m.primeFactors ⊆ S) :
    weight (support m n \ S) ≤ radicalLog n := by
  apply weight_le
  intro p hp
  exact (mem_union.mp (support_sub hn hp)).resolve_left (fun h => (mem_sdiff.mp hp).2 (hm h))

lemma height_eq (h : m < n) : height m (n-m) = log n := by
  rw [height,Nat.add_sub_of_le h.le]

lemma point_inj {T : Finset ℕ} {a : ℕ → ℕ} (h : ∀ i ∈ T, a i < n)
    (hi : Set.InjOn a ↑T) : Set.InjOn (fun i => point (a i) (n-a i)) ↑T := by
  intro i u j v eq
  have nz : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h i u;omega)
  change point (a i) (n-a i) = point (a j) (n-a j) at eq
  rw [point,point,Nat.add_sub_of_le (h i u).le,Nat.add_sub_of_le (h j v).le,
    div_left_inj' nz] at eq
  exact hi u v (Nat.cast_injective eq)

#print axioms rad_square
#print axioms support_rem
#print axioms point_inj
end
end Defect
