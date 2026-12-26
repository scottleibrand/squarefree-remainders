import MixedPowers
import TwinTotal

/-! Put the small, intermediate and large product ranges together. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
open Filter

lemma budget (s : Setup k j R) : BudgetAt R (bits k j) (R^(4200*k)) ((R^(42*k))^3) (R^(42*k)) := by
  have rp := s.pos
  have large := s.large
  have kp := s.kp
  have t : 24 ≤ R^1 := by simp;omega
  refine ⟨s.limit,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.pow_le_pow_right rp (by omega),?_,?_⟩
  · apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp;omega : 2 ≤ R^1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ t) 2))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul t
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by simp;omega : 720 ≤ R^1)) 4))).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma make_data (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R^(42*k))
    (eq : ∀ i ∈ S, eqn false (p i) = h) (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (inj : Set.InjOn (xy ∘ p) ↑S) :
    Data p S (R^(42*k)) (bits k j) (R^(4200*k)) ((R^(42*k))^3) h := by
  refine ⟨⟨fun i hi => (vol i hi).vp,
    fun i hi a ha => ((vol i hi).diff (vol a ha)).trans_lt w.wedge,inj⟩,
    hn,hr,eq,fun i hi => (vol i hi).sp,fun i hi => (vol i hi).rp,?_,
    fun i hi => (vol i hi).rows.1,fun i hi => (vol i hi).rows.2⟩
  intro i hi
  have kp := w.kp
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul hr (vol i hi).u.2.2).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right w.pos (by omega)

lemma rectangle (w : Setup k j R) (a : Data p S (R^(42*k)) (bits k j) (R^(4200*k)) ((R^(42*k))^3) h)
    {s : ℕ} (scale : s ≤ 42*k) (div : (↑(R^s:ℕ):ℤ) ∣ h) (hr : h.natAbs ≤ R*R^s)
    (un : ∀ i ∈ S, UnitPair (R^s) (p i))
    (u : i ≤ 21*k) (v : m ≤ 21*k) (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  have rp := w.pos
  have kp := w.kp
  by_cases lo : 24*k ≤ i+m
  · by_cases hi : i+m ≤ 30*k
    · have u' (i) (hi : i ∈ S) := (un i hi).sub
        (pow_dvd_pow R (by unfold precision;omega : precision k s ≤ s))
      apply (middle (budget w) a div hr u' ar (costs w.large kp u v lo hi scale)).trans
      rw [show 24*k+23 = 24*k+22+1 by omega,pow_succ' R (24*k+22)]
      exact Nat.mul_le_mul_right _ (by have := w.large;omega)
    apply (upper w.limit a (Nat.pow_le_pow_right rp (by omega)) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*k) : R^(42*k)/(R^i)^2 ≤ R^(42*k-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Mixed
