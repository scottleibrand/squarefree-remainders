import CenterLimit
import MertensOne

/-! A one-sided weighted Mertens estimate on a logarithmic prime interval.
The loss at the endpoints stays explicit until after the cofactor cutoff. -/
open Finset Filter Topology Real MeasureTheory
noncomputable section
namespace CenterWindow
open DivisorMean

def large (a b : ℝ) := ps (exp b) \ ps (exp a)
def share (b : ℝ) (p : ℕ) : ℝ := log p / p * (1/log p - 1/b)
def primeShare (a b : ℝ) : ℝ := ∑ p ∈ large a b, share b p

lemma ps_iff {s : ℝ} {p : ℕ} : p ∈ ps (exp s) ↔ p.Prime ∧ log p ≤ s := by
  rw [ps,mem_filter,mem_Icc,Nat.le_floor_iff (exp_pos s).le]
  constructor
  · rintro ⟨⟨hp,he⟩,h⟩
    exact ⟨h, (log_le_iff_le_exp (by positivity)).mpr he⟩
  rintro ⟨hp,h⟩
  exact ⟨⟨hp.pos,(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h⟩,hp⟩

lemma large_iff {a b : ℝ} {p : ℕ} :
    p ∈ large a b ↔ p.Prime ∧ a < log p ∧ log p ≤ b := by
  rw [large,Finset.mem_sdiff,ps_iff,ps_iff]
  constructor
  · rintro ⟨⟨h,hb⟩,ha⟩
    exact ⟨h,lt_of_not_ge (fun e => ha ⟨h,e⟩),hb⟩
  rintro ⟨h,ha,hb⟩
  exact ⟨⟨h,hb⟩,fun t => ha.not_ge t.2⟩

lemma reciprocal_ct {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / t^k) (Set.Icc a b) :=
  continuousOn_const.div (continuousOn_id.pow _) (fun _ ht => pow_ne_zero _ (ha.trans_le ht.1).ne')

lemma reciprocal_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in Set.Icc a b, 1/u^2) = 1/a - 1/b := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h : 0 ∉ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact fun e => ha.not_ge e.1
  have t := integral_zpow (n:=-2) (Or.inr ⟨by norm_num,h⟩)
  norm_num [one_div] at t ⊢
  rw [t]
  ring

def layer (b : ℝ) (p : ℕ) (u : ℝ) :=
  (Set.Icc (log p) b).indicator (fun t => log p / p * (1/t^2)) u

lemma layer_int {a b : ℝ} (ha : 0 < a) (p : ℕ) :
    IntegrableOn (layer b p) (Set.Icc a b) :=
  ((reciprocal_ct ha 2).integrableOn_Icc.const_mul _).indicator measurableSet_Icc

lemma layer_eq {a b : ℝ} (ha : 0 < a) {p : ℕ} (hp : p ∈ large a b) :
    (∫ u in Set.Icc a b, layer b p u) = share b p := by
  obtain ⟨_,hl,hr⟩ := large_iff.mp hp
  unfold layer
  rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc hl.le le_rfl),
      integral_const_mul,reciprocal_integral (ha.trans hl) hr]
  rfl

lemma layer_sum {a b u : ℝ} (hu : u ∈ Set.Icc a b) :
    (∑ p ∈ large a b, layer b p u) = (first (exp u) - first (exp a)) * (1/u^2) := by
  have sub : ps (exp a) ⊆ ps (exp u) := by
    intro p hp
    obtain ⟨h,t⟩ := ps_iff.mp hp
    exact ps_iff.mpr ⟨h,t.trans hu.1⟩
  have e : (large a b).filter (fun p : ℕ => log p ≤ u) = large a u := by
    ext p
    rw [mem_filter,large_iff,large_iff]
    exact ⟨fun t => ⟨t.1.1,t.1.2.1,t.2⟩,
      fun t => ⟨⟨t.1,t.2.1,t.2.2.trans hu.2⟩,t.2.2⟩⟩
  rw [first,first,← sum_sdiff_eq_sub sub,← show large a u = ps (exp u) \ ps (exp a) from rfl,← e,
    Finset.sum_mul,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [layer,Set.indicator,Set.mem_Icc,hu.2,and_true]

#print axioms large_iff
#print axioms layer_eq
#print axioms layer_sum

end CenterWindow
