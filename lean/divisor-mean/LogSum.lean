import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite summation tools for divisor problems. -/
open Filter Topology MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
namespace DivisorMean

def summ (f : ArithmeticFunction ℝ) (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, f n

lemma factors {f : ℕ → ℕ → ℝ} (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x/a⌋₊, f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine sum_bij (fun t _ => ⟨t.1*t.2,(t.1,t.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma, mem_Icc] at h
    have ha := h.1.1
    have hb := h.2.1
    have hx' := (Nat.le_floor_iff (by positivity : 0 ≤ x/a)).mp h.2.2
    rw [le_div_iff₀' (by positivity)] at hx'
    have hp : 0 < a*b := Nat.mul_pos ha hb
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.le_floor_iff hx).mpr
      (by rw [Nat.cast_mul]; exact hx')⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    have he : (a,b) = (c,d) := congrArg (fun t : Σ _ : ℕ, ℕ × ℕ => t.2) h
    cases he
    rfl
  · rintro ⟨n,a,b⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨_,le⟩,eq,nz⟩ := h
    subst n
    have ha : 0 < a := Nat.pos_of_ne_zero (fun he => nz (by simp [he]))
    have hb : 0 < b := Nat.pos_of_ne_zero (fun he => nz (by simp [he]))
    refine ⟨⟨a,b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,
      (Nat.le_mul_of_pos_right a hb).trans le⟩, mem_Icc.mpr ⟨hb,?_⟩⟩,rfl⟩
    change b ≤ ⌊x/a⌋₊
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀' (by positivity), ← Nat.cast_mul]
    exact (Nat.le_floor_iff hx).mp le

theorem summ_mul (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 ≤ x) :
    summ (f*g) x = ∑ a ∈ Icc 1 ⌊x⌋₊, f a * summ g (x/a) := by
  unfold summ
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  exact factors (f := fun a b => f a * g b) x hx

abbrev Z : ArithmeticFunction ℝ := ↑ζ
lemma zon {n : ℕ} (h : n ≠ 0) : Z n = 1 := by
  simp [Z,natCoe_apply,zeta_apply_ne h]

lemma summ_z (x : ℝ) : summ Z x = ⌊x⌋₊ := by
  have h : summ Z x = ∑ _n ∈ Icc 1 ⌊x⌋₊, (1:ℝ) :=
    sum_congr rfl fun n hn => zon (by have := (mem_Icc.mp hn).1; omega)
  rw [h]
  simp [Nat.card_Icc]

theorem summ_z_mul (f : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 ≤ x) :
    summ (Z*f) x = ∑ a ∈ Icc 1 ⌊x⌋₊, summ f (x/a) := by
  rw [summ_mul _ _ hx]
  exact sum_congr rfl fun a ha => by
    rw [zon (show a ≠ 0 by have := (mem_Icc.mp ha).1; omega),one_mul]

def term (k : ℕ) (x t : ℝ) := (Real.log x - Real.log t)^k / t
lemma integral_term (k : ℕ) {x y : ℝ} (hy : 1 ≤ y) :
    (∫ t in (1:ℝ)..y, term k x t) =
      ((Real.log x)^(k+1) - (Real.log x - Real.log y)^(k+1)) / (k+1:ℝ) := by
  let F (t : ℝ) := -((Real.log x - Real.log t)^(k+1))/(k+1:ℝ)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 1 y) : HasDerivAt F (term k x t) t := by
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have d := (((((Real.hasDerivAt_log ht0.ne').const_sub (Real.log x)).pow (k+1))).neg).div_const
      (k+1:ℝ)
    convert d using 1
    unfold term
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hc : ContinuousOn (term k x) (Set.uIcc 1 y) := by
    rw [Set.uIcc_of_le hy]
    have hz : ∀ t ∈ Set.Icc (1:ℝ) y, t ≠ 0 :=
      fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact ((continuousOn_const.sub (continuousOn_id.log hz)).pow k).div continuousOn_id hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold F
  rw [Real.log_one, sub_zero]
  ring

lemma term_anti (k : ℕ) {x y : ℝ} (hy : y ≤ x) :
    AntitoneOn (term k x) (Set.Icc 1 y) := by
  intro a ha b hb ab
  have ha' := lt_of_lt_of_le zero_lt_one ha.1
  have hb' := ha'.trans_le ab
  have l := Real.log_le_log hb' (hb.2.trans hy)
  exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr (Real.log_le_log ha' (ha.2.trans hy))) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr l)
    (sub_le_sub_left (Real.log_le_log ha' ab) _) _) ha' ab

theorem log_sum (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |(∑ a ∈ Icc 1 ⌊x⌋₊, term k x a) - (Real.log x)^(k+1)/(k+1:ℝ)| ≤ (Real.log x)^k := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hx
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := zero_lt_one.trans_le hp
  have hx' := zero_lt_one.trans_le hx
  have hnx : (n:ℝ) ≤ x := Nat.floor_le hx'.le
  have anti : AntitoneOn (term k x) (Set.Icc (↑(1:ℕ)) (n:ℝ)) := by
    rw [Nat.cast_one]
    exact term_anti _ hnx
  have hl := AntitoneOn.integral_le_sum_Ico hn anti
  have hu := AntitoneOn.sum_le_integral_Ico hn anti
  rw [Nat.cast_one, integral_term _ hp, sub_div] at hl hu
  rw [sum_Ico_add' (fun a : ℕ => term k x a) 1 n 1] at hu
  have eq : Icc 1 n = Ico 1 (n+1) := by ext; simp
  have hL : 0 ≤ Real.log x - Real.log n := sub_nonneg.mpr (Real.log_le_log hp' hnx)
  have hR : Real.log x - Real.log n ≤ 1 := by
    rw [← Real.log_div hx'.ne' hp'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx' hp')).trans
    have h : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
    rw [sub_le_iff_le_add, div_le_iff₀ hp']
    linarith
  have rem : (Real.log x - Real.log n)^(k+1)/(k+1:ℝ) ≤ (Real.log x)^k := by
    have le := pow_le_pow_left₀ hL (sub_le_self (Real.log x) (Real.log_nonneg hp)) k
    refine (div_le_self (by positivity) (by simp)).trans ?_
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hR).trans le
  rw [eq]
  apply abs_le.mpr
  constructor
  · rw [sum_Ico_succ_top hn]
    have t : 0 ≤ term k x n := div_nonneg (pow_nonneg hL _) hp'.le
    linarith
  · rw [← sum_Ico_consecutive (f := fun a : ℕ => term k x a) (n := 1+1) (by decide)
        (show 1+1 ≤ n+1 by omega)]
    have z : 0 ≤ (Real.log x - Real.log n)^(k+1)/(k+1:ℝ) := by positivity
    have hh : (∑ a ∈ Ico (1:ℕ) (1+1), term k x a) = (Real.log x)^k := by
      simp [term]
    rw [hh]
    linarith
end DivisorMean
