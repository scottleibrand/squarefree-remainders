import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite differences isolate any one value of a finite power sum.
Coefficients of coincident values add, so the argument does not
require the values to be distinct. -/
namespace PairLfun
open Finset Filter
open scoped Classical
noncomputable section

def Geometric (p : ℝ) (s : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖s n‖ ≤ C*p^n

variable {ι : Type*} {s : Finset ι} {f : ι → ℂ} {p : ℝ}

private theorem shift {g : ℕ → ℂ} (pp : 0 < p) (growth : Geometric p g) (z : ℂ) :
    Geometric p (fun n => g (n+1)-z*g n) := by
  obtain ⟨C,cp,b⟩ := growth
  refine ⟨C*p + ‖z‖*C,by positivity,?_⟩
  filter_upwards [b,(tendsto_add_atTop_nat 1).eventually b] with n bn bn1
  have up : ‖g (n+1)‖ ≤ C*p^(n+1) := bn1
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add up (mul_le_mul_of_nonneg_left bn (norm_nonneg _))).trans_eq (by ring)

private theorem isolate (pp : 0 < p)
    (growth : Geometric p (fun n => ∑ i ∈ s, f i ^ n))
    (x : ℂ) (B : Finset ℂ) (out : x ∉ B) :
    ∃ c : ℂ → ℂ, c x ≠ 0 ∧ (∀ z ∈ B, c z = 0) ∧
      Geometric p (fun n => ∑ i ∈ s, c (f i) * f i ^ n) := by
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,one_ne_zero,by simp,by simpa using growth⟩
  | @insert z T _ ih =>
    have ne : x ≠ z := fun e => out (mem_insert.mpr (.inl e))
    obtain ⟨c,nz,zero,prev⟩ := ih (fun e => out (mem_insert.mpr (.inr e)))
    let d := fun w => c w * (w-z)
    refine ⟨d,mul_ne_zero nz (sub_ne_zero.mpr ne),?_,?_⟩
    · intro w m
      rcases mem_insert.mp m with rfl | m
      · simp [d]
      simp [d,zero w m]
    have e : (fun n : ℕ => ∑ i ∈ s, d (f i)*f i^n) =
        fun n => (∑ i ∈ s, c (f i)*f i^(n+1)) - z*(∑ i ∈ s, c (f i)*f i^n) := by
      funext n
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intros
      unfold d
      ring
    rw [e]
    exact shift pp prev z

private theorem single_term {x c : ℂ} (pp : 0 < p)
    (hc : c ≠ 0) (growth : Geometric p (fun n => c*x^n)) : ‖x‖ ≤ p := by
  obtain ⟨C,_,b⟩ := growth
  by_contra! h
  have cp := norm_pos_iff.mpr hc
  have lim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div pp).mpr h)
  obtain ⟨n,bn,gt⟩ := (b.and (lim.eventually (eventually_gt_atTop (C/‖c‖)))).exists
  change C/‖c‖ < (‖x‖/p)^n at gt
  rw [norm_mul,norm_pow] at bn
  rw [div_pow,div_lt_div_iff₀ cp (by positivity),mul_comm _ ‖c‖] at gt
  exact gt.not_ge bn

theorem power_sum_bound (pp : 0 < p)
    (growth : Geometric p (fun n => ∑ i ∈ s, f i ^ n))
    {i : ι} (hi : i ∈ s) : ‖f i‖ ≤ p := by
  obtain ⟨c,cn,zero,g⟩ := isolate pp growth (f i) ((s.image f).erase (f i)) (notMem_erase _ _)
  let T := s.filter (fun j => f j=f i)
  have tp : 0 < T.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have e : (fun n : ℕ => ∑ j ∈ s, c (f j)*f j^n) =
      fun n => ((T.card:ℂ)*c (f i))*f i^n := by
    funext n
    rw [mul_assoc]
    have a : ∑ j ∈ T, c (f j)*f j^n = ∑ j ∈ s, c (f j)*f j^n := by
      apply sum_subset (filter_subset _ _)
      intro j m h
      have ne : f j ≠ f i := fun q => h (mem_filter.mpr ⟨m,q⟩)
      rw [zero _ (mem_erase.mpr ⟨ne,mem_image_of_mem _ m⟩),zero_mul]
    rw [← a]
    have b (j : ι) (m : j ∈ T) : c (f j)*f j^n=c (f i)*f i^n := by rw [(mem_filter.mp m).2]
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul]
  rw [e] at g
  exact single_term pp (mul_ne_zero (Nat.cast_ne_zero.mpr tp.ne') cn) g

#print axioms power_sum_bound
end
end PairLfun
