import PairCRTGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Peel good prime divisors one at a time. Keep the product of the
primes with both frequencies zero as a witness dividing the core
and both frequencies. The final (possibly composite) factor is trivial. -/
namespace PairCRT
open Finset PairSieve
open scoped Real

private theorem single (law : PairLocal.unitBound) {p : ℕ} (pr : p.Prime) (big : 2 < p)
    [NeZero p] {t : ℤ} (nd : ¬p ∣ t.natAbs) (ψ : AddChar (ZMod p) ℂ)
    (inj : Function.Injective ψ) (c d : ℕ) :
    ∃ e : ℕ, e ∣ p ∧ e ∣ c ∧ e ∣ d ∧
      ‖transform (graph p t) ψ c d‖ * √p ≤ 3*p*√e := by
  by_cases freq : p ∣ c ∧ p ∣ d
  · refine ⟨p, dvd_refl _, freq.1, freq.2, ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (graph_trivial t ψ c d).trans (by linarith [Nat.cast_nonneg (α := ℝ) p])
  · refine ⟨1, one_dvd _, one_dvd _, one_dvd _, ?_⟩
    calc
      _ ≤ 3 * √p * √p := mul_le_mul_of_nonneg_right
        (graph_prime law pr big nd ψ inj freq) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity), Nat.cast_one,
        Real.sqrt_one, mul_one]

private theorem peel {p n : ℕ} {W : Finset ℕ} {t : ℤ} (new : p ∉ W)
    (good : Good (p*n) (insert p W) t) :
    p.Coprime n ∧ Good n W t := by
  obtain ⟨pr, _, _, once, _⟩ := good p (mem_insert_self _ _)
  constructor
  · apply pr.coprime_iff_not_dvd.mpr
    intro dv
    exact once (by rw [sq]; exact Nat.mul_dvd_mul_left p dv)
  · intro u hu
    obtain ⟨pu, big, dv, one, nt⟩ := good u (mem_insert_of_mem hu)
    have dist : u ≠ p := fun eq => new (eq ▸ hu)
    have co := (Nat.coprime_primes pu pr).mpr dist
    exact ⟨pu, big, co.dvd_mul_left.mp dv, fun h => one (dvd_mul_of_dvd_right h _), nt⟩

theorem core_dvd {h : ℕ} {W : Finset ℕ} {t : ℤ} (good : Good h W t) : core W ∣ h := by
  induction W using Finset.induction_on generalizing h with
  | empty => simp [core]
  | @insert p W new ih =>
    obtain ⟨n, rfl⟩ := (good p (mem_insert_self _ _)).2.2.1
    rw [core, prod_insert new]
    exact Nat.mul_dvd_mul_left p (ih (peel new good).2)

theorem core_pos {h : ℕ} {W : Finset ℕ} {t : ℤ} (good : Good h W t) : 0 < core W :=
  Finset.prod_pos fun p hp => (good p hp).1.pos

theorem graph_estimate (law : PairLocal.unitBound) {h : ℕ} [NeZero h]
    {W : Finset ℕ} {t : ℤ} (good : Good h W t)
    (ψ : AddChar (ZMod h) ℂ) (inj : Function.Injective ψ) (c d : ℕ) :
    ∃ e : ℕ, e ∣ core W ∧ e ∣ c ∧ e ∣ d ∧
      ‖transform (graph h t) ψ c d‖ * √(core W) ≤ 3^W.card * h * √e := by
  induction W using Finset.induction_on generalizing h with
  | empty =>
    refine ⟨1, one_dvd _, one_dvd _, one_dvd _, ?_⟩
    simpa [core] using graph_trivial t ψ c d
  | @insert p W new ih =>
    obtain ⟨pr, big, dv, _, nd⟩ := good p (mem_insert_self _ _)
    obtain ⟨n, rfl⟩ := dv
    let : NeZero p := ⟨pr.ne_zero⟩
    let : NeZero n := ⟨right_ne_zero_of_mul (NeZero.ne (p*n))⟩
    obtain ⟨co, rest⟩ := peel new good
    obtain ⟨φ, hi, χ, hj, eq⟩ := split_transform co (graph p t) (graph n t) ψ inj c d
    obtain ⟨f, fp, fc, fd, one⟩ := single law pr (by omega) nd φ hi c d
    obtain ⟨e, ew, ec, ed, many⟩ := ih rest χ hj
    have disj := (co.of_dvd_left fp).of_dvd_right (ew.trans (core_dvd rest))
    have core_eq : core (insert p W) = p*core W := prod_insert new
    refine ⟨f*e, core_eq.symm ▸ Nat.mul_dvd_mul fp ew, disj.mul_dvd_of_dvd_of_dvd fc ec,
      disj.mul_dvd_of_dvd_of_dvd fd ed, ?_⟩
    rw [graph_product co, eq, norm_mul, core_eq, Nat.cast_mul, Real.sqrt_mul (by positivity),
      card_insert_of_notMem new, pow_succ, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (by positivity)]
    convert mul_le_mul one many (by positivity) (by positivity) using 1 <;> ring

#print axioms PairCRT.graph_estimate
end PairCRT
