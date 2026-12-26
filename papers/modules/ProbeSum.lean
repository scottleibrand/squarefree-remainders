import ProbeSumBase
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum a delayed comparison of dyadic bands. A positive delay lets the
earlier count stop at the original X, even on a partially filled band. -/
namespace Probe
open Finset Real Filter
open scoped Classical
noncomputable section
variable {P Q : ℕ → Prop} {K X Y : ℕ} {C β : ℝ}

lemma total_nn (P : ℕ → Prop) (X : ℕ) : 0 ≤ total P X := Nat.cast_nonneg _
lemma band_nn (P : ℕ → Prop) (L : ℕ) : 0 ≤ band P L := Nat.cast_nonneg _

lemma total_mono (P : ℕ → Prop) (le : X ≤ Y) : total P X ≤ total P Y := by
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right le))

lemma total_step (P : ℕ → Prop) (L : ℕ) :
    total P (2^(L+1)) = total P (2^L) + band P L := by
  have big : 2^L ≤ (2:ℕ)^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq : Icc 1 (2^(L+1):ℕ) = Icc 1 (2^L) ∪ Ioc (2^L) (2^(L+1)) := by
    ext n
    rw [mem_union,mem_Icc,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint ((Icc 1 (2^L:ℕ)).filter P) ((Ioc (2^L) (2^(L+1))).filter P) := by
    rw [disjoint_left]
    intro n a b
    exact (mem_Ioc.mp (mem_filter.mp b).1).1.not_ge (mem_Icc.mp (mem_filter.mp a).1).2
  rw [total,total,band,eq,filter_union,card_union_of_disjoint dis,Nat.cast_add]

lemma after_eight (incl : ∀ n, 8 ≤ n → P n → Q n) (X : ℕ) :
    total P X ≤ total Q X + 7 := by
  have sub : (Icc 1 X).filter P ⊆ (Icc 1 X).filter Q ∪ Icc 1 7 := by
    intro n hn
    obtain ⟨i,p⟩ := mem_filter.mp hn
    by_cases gt : 8 ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨i,incl n gt p⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp i).1,by omega⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  rw [show (Icc 1 7 : Finset ℕ).card = 7 by decide] at b
  unfold total
  exact_mod_cast b

/-- Keep the original coefficient of the earlier count. A geometric
error reserve covers each new dyadic band exactly. -/
theorem aggregate_scaled {G : ℝ} (gp : 0 < G) (kp : 1 ≤ K) (cp : 0 < C) (bp : 0 < β)
    (step : ∀ᶠ L : ℕ in atTop, band P (L+K) ≤ G*band Q L + C*((2:ℝ)^L)^β) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X →
      total P X ≤ G * total Q X + D * (X:ℝ)^β := by
  obtain ⟨m,start⟩ := eventually_atTop.1 step
  let A := total P (2^(m+K))
  let B := C / ((2:ℝ)^β - 1)
  have an : 0 ≤ A := total_nn _ _
  have dp : 0 < (2:ℝ)^β - 1 := sub_pos.mpr (one_lt_rpow (by norm_num) bp)
  have bpos : 0 < B := div_pos cp dp
  have scale : B * ((2:ℝ)^β - 1) = C := div_mul_cancel₀ _ dp.ne'
  have acc (L : ℕ) :
      total P (2^(L+K)) ≤ A + G * total Q (2^L) + B * ((2:ℝ)^L)^β := by
    have small (j : ℕ) (low : j ≤ m) :
        total P (2^(j+K)) ≤ A + G * total Q (2^j) + B * ((2:ℝ)^j)^β := by
      have le : total P (2^(j+K)) ≤ A := total_mono _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact (le.trans (le_add_of_nonneg_right (mul_nonneg gp.le (total_nn ..)))).trans
        (le_add_of_nonneg_right (by positivity))
    induction L with
    | zero => exact small 0 (Nat.zero_le m)
    | succ j ih =>
      by_cases early : j < m
      · exact small _ early
      have delta := start j (le_of_not_gt early)
      have paid : B * ((2:ℝ)^(j+1))^β = B * ((2:ℝ)^j)^β + C * ((2:ℝ)^j)^β := by
        rw [pow_succ,mul_rpow (by positivity) (by norm_num)]
        linarith only [congrArg (fun c => c * ((2:ℝ)^j)^β) scale]
      rw [show j.succ+K=j+K+1 by omega,total_step,total_step Q j,paid]
      linarith only [ih,delta]
  refine ⟨A+B,add_pos_of_nonneg_of_pos an bpos,?_⟩
  intro X xp
  let L := Nat.log 2 X + 1 - K
  have lower : 2^L ≤ X := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L ≤ Nat.log 2 X by unfold L;omega)).trans (Nat.pow_log_le_self 2 (by omega))
  have upper : X ≤ 2^(L+K) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold L;omega))
  have one : 1 ≤ (X:ℝ)^β := one_le_rpow (by exact_mod_cast xp) bp.le
  have power : ((2:ℝ)^L)^β ≤ (X:ℝ)^β := rpow_le_rpow (by positivity)
    (by exact_mod_cast lower) bp.le
  apply ((total_mono P upper).trans (acc L)).trans
  linarith only [mul_le_mul_of_nonneg_left (total_mono Q lower) gp.le,
    mul_le_mul_of_nonneg_left one an,mul_le_mul_of_nonneg_left power bpos.le]

theorem aggregate_add (kp : 1 ≤ K) (cp : 0 < C) (bp : 0 < β)
    (step : ∀ᶠ L : ℕ in atTop, band P (L+K) ≤ C*band Q L + C*((2:ℝ)^L)^β) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X →
      total P X ≤ C * total Q X + D * (X:ℝ)^β := aggregate_scaled cp kp cp bp step

theorem aggregate (kp : 1 ≤ K) (cp : 0 < C) (bp : 0 < β)
    (step : ∀ᶠ L : ℕ in atTop, band P (L+K) ≤ C*band Q L + C*((2:ℝ)^L)^β) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X →
      total P X ≤ D * (total Q X + (X:ℝ)^β) := by
  obtain ⟨D,dp,ok⟩ := aggregate_add kp cp bp step
  refine ⟨C+D,add_pos cp dp,fun X xp => (ok X xp).trans ?_⟩
  linarith only [mul_nonneg dp.le (total_nn Q X),
    mul_nonneg cp.le (show 0 ≤ (X:ℝ)^β by positivity)]

#print axioms after_eight
#print axioms aggregate_scaled
#print axioms aggregate_add
#print axioms aggregate

end
end Probe
