import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A direct proof of the fixed point for the two-sample kernel.
There are two complementary pairs of branches. Each pair integrates to a rectangle. -/
noncomputable section
open MeasureTheory Set
namespace Peaks

def roof (s x y : ℝ) : ℝ := 6 * max 0 (min (min x y) (min (s-x) (s-y)))

lemma roof_nonneg (s x y : ℝ) : 0 ≤ roof s x y :=
  mul_nonneg (by norm_num) (le_max_left _ _)

lemma roof_eq_zero {s x y : ℝ} (h : x ≤ 0 ∨ y ≤ 0 ∨ s ≤ x ∨ s ≤ y) :
    roof s x y = 0 := by
  have e : min (min x y) (min (s-x) (s-y)) ≤ 0 := by
    rcases h with h|h|h|h
    · exact min_le_of_left_le (min_le_of_left_le h)
    · exact min_le_of_left_le (min_le_of_right_le h)
    · exact min_le_of_right_le (min_le_of_left_le (sub_nonpos.mpr h))
    · exact min_le_of_right_le (min_le_of_right_le (sub_nonpos.mpr h))
  rw [roof,max_eq_left e,mul_zero]

lemma roof_mul {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    s * roof 1 (x/s) (y/s) = roof s x y := by
  unfold roof
  rw [mul_left_comm,mul_max_of_nonneg _ _ hs.le,mul_zero]
  simp only [mul_min_of_nonneg _ _ hs.le,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne']

lemma ramp {b : ℝ} (hb : b ≤ 1) :
    (∫ p in (0:ℝ)..1, max 0 (b-p)) = (max 0 b)^2/2 := by
  let t := max 0 b
  have h : 0 ≤ t := le_max_left _ _
  have k : t ≤ 1 := max_le zero_le_one hb
  have c : Continuous (fun p : ℝ => max 0 (b-p)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 t) (c.intervalIntegrable t 1)]
  have l : (∫ p in (0:ℝ)..t, max 0 (b-p)) = ∫ p in (0:ℝ)..t, t-p := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le h] at hp
    dsimp only
    unfold t at *
    rcases le_total b 0 with w|w
    · rw [max_eq_left w] at *
      rw [max_eq_left (by linarith [hp.1] : b-p ≤ 0)]
      linarith [hp.1,hp.2]
    · rw [max_eq_right w] at *
      exact max_eq_right (by linarith [hp.2])
  have r : (∫ p in t..(1:ℝ), max 0 (b-p)) = ∫ _ in t..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le k] at hp
    exact max_eq_left (sub_nonpos.mpr ((le_max_right 0 b).trans hp.1))
  rw [l,r,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun p : ℝ => p) from continuous_id).intervalIntegrable 0 t),intervalIntegral.integral_const,
    intervalIntegral.integral_const,integral_id,smul_eq_mul,smul_eq_mul]
  unfold t
  ring

def cut (a b p : ℝ) := max 0 (min a (b-p))

lemma cut_int {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (∫ p in (0:ℝ)..1, cut a b p) = (max 0 b)^2/2 - (max 0 (b-a))^2/2 := by
  have e (p : ℝ) : cut a b p = max 0 (b-p) - max 0 (b-a-p) := by
    simp only [cut,max_def,min_def]
    split_ifs <;> linarith
  simp_rw [e]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun p : ℝ => max 0 (b-p))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun p : ℝ => max 0 (b-a-p))).intervalIntegrable _ _),
    ramp hb,ramp (show b-a ≤ 1 by linarith)]

lemma cuts {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ p in (0:ℝ)..1, cut a b p + cut b a p) = a*b := by
  have c (u v : ℝ) : Continuous (cut u v) := by unfold cut; fun_prop
  rw [intervalIntegral.integral_add ((c a b).intervalIntegrable _ _)
    ((c b a).intervalIntegrable _ _),cut_int ha.1 hb.2,cut_int hb.1 ha.2,
    max_eq_right ha.1,max_eq_right hb.1]
  rcases le_total a b with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring

def branches (F : ℝ → ℝ → ℝ) (x y p : ℝ) : ℝ :=
  let s := 1-p
  s*(F (x/s) (y/s) + F ((x-p)/s) ((y-p)/s) +
      (F (x/s) ((y-p)/s) + F ((x-p)/s) (y/s)))

def fixed (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    (∫ p in Ioo (0:ℝ) 1, branches F x y p) = F x y

lemma roof_branches (x y : ℝ) {p : ℝ} (hp : p < 1) :
    branches (roof 1) x y p =
    6*((cut (min x y) (min (1-x) (1-y)) p + cut (min (1-x) (1-y)) (min x y) p) +
    (cut (min x (1-y)) (min (1-x) y) p + cut (min (1-x) y) (min x (1-y)) p)) := by
  have h := sub_pos.mpr hp
  simp only [branches,mul_add,roof_mul h]
  simp only [roof,cut,← min_sub_sub_right,
    show 1-p-(x-p)=1-x by ring,show 1-p-(y-p)=1-y by ring,
    show 1-p-x=1-x-p by ring,show 1-p-y=1-y-p by ring]
  simp only [min_comm,min_left_comm,min_assoc]

lemma roof_fixed : fixed (roof 1) := by
  intro x hx y hy
  let u := 1-x
  let v := 1-y
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  have mi {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      min a b ∈ Icc (0:ℝ) 1 := ⟨le_min ha.1 hb.1, min_le_of_left_le ha.2⟩
  rw [setIntegral_congr_fun measurableSet_Ioo (fun p hp => roof_branches x y hp.2),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have ic (a b : ℝ) : IntervalIntegrable (fun p => cut a b p + cut b a p) volume 0 1 :=
    (by unfold cut; fun_prop : Continuous (fun p => cut a b p + cut b a p)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ic _ _) (ic _ _),cuts (mi hx hy) (mi hu hv),
    cuts (mi hx hv) (mi hu hy),roof, max_eq_right (le_min (mi hx hy).1 (mi hu hv).1)]
  dsimp only [u,v]
  congr 1
  rcases le_total x y with a|a
  · rw [min_eq_left a,min_eq_right (show 1-y ≤ 1-x by linarith)]
    rcases le_total x (1-y) with b|b
    · rw [min_eq_left b,min_eq_right (show y ≤ 1-x by linarith)]; ring
    · rw [min_eq_right b,min_eq_left (show 1-x ≤ y by linarith)]; ring
  · rw [min_eq_right a,min_eq_left (show 1-x ≤ 1-y by linarith)]
    rcases le_total x (1-y) with b|b
    · rw [min_eq_left b,min_eq_right (show y ≤ 1-x by linarith),
          min_eq_left (show y ≤ 1-x by linarith)]; ring
    · rw [min_eq_right b,min_eq_left (show 1-x ≤ y by linarith),
          min_eq_right (show 1-x ≤ y by linarith)]; ring

#print axioms roof_fixed
end Peaks
