import DeltaMarker
import DeltaPairWeight
import Mathlib.Topology.UnitInterval

/-! Every distinct prime dividing n contributes one atom. The deficit in
the total mass bounds the effect of all nonsimple prime powers together. -/
noncomputable section
open Finset Real DeltaLimit
namespace DivisorProfile

abbrev Space := ℕ → Set.Icc (0:ℝ) 1

def ratio (x p : ℕ) := log p / log x
def moment (x n j : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (ratio x p)^(j+1)
def point (x n : ℕ) : Space :=
  fun j => Set.projIcc _ _ zero_le_one (moment x n j)

structure Valid (x n : ℕ) : Prop where
  large : 0 < log x
  pos : 0 < n
  le : n ≤ x

variable {x n : ℕ}

lemma valid_of_mem (hx : 2 ≤ x) (hn : n ∈ Icc 1 x) : Valid x n :=
  ⟨log_pos (by exact_mod_cast (show 1 < x from hx)),(mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩

lemma ratio_mem (h : Valid x n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    ratio x p ∈ Set.Icc (0:ℝ) 1 := by
  have hpos : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  exact ⟨div_nonneg (log_nonneg hpos) h.large.le,(div_le_one h.large).mpr
    (log_le_log (by linarith) (by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans h.le))⟩

lemma first (h : Valid x n) : (∑ p ∈ n.primeFactors, ratio x p) ≤ 1 := by
  simp only [ratio,← sum_div]
  rw [div_le_one h.large]
  have h' := log_le_log (by exact_mod_cast h.pos : (0:ℝ) < n) (by exact_mod_cast h.le : (n:ℝ) ≤ x)
  rw [DeltaOrder.split_log h.pos] at h'
  refine le_trans (sum_le_sum fun p hp => ?_) h'
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast pr.pos))
    (by exact_mod_cast (pr.dvd_iff_one_le_factorization nz).mp dv)

lemma moment_mem (h : Valid x n) (j : ℕ) : moment x n j ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun p hp => pow_nonneg (ratio_mem h hp).1 _,?_⟩
  refine le_trans (sum_le_sum fun p hp => ?_) (first h)
  obtain ⟨lo,hi⟩ := ratio_mem h hp
  rw [pow_succ']
  exact mul_le_of_le_one_right lo (pow_le_one₀ lo hi)

lemma point_val (h : Valid x n) (j : ℕ) : (point x n j : ℝ) = moment x n j := by
  rw [point, Set.projIcc_of_mem _ (moment_mem h j)]

lemma first_def (x n : ℕ) : moment x n 0 = ∑ p ∈ n.primeFactors, ratio x p := by
  simp [moment]

#print axioms point_val
end DivisorProfile
