import CenterGcd
import Divisors

/-! Count ordered pairs of divisors from a common fixed window. -/
open Finset
noncomputable section
namespace CenterWindow
open DeltaLimit

def hits (y z : ℝ) (n : ℕ) : ℝ := ((band y z).filter fun d => d ∣ n).card

def squareSum (w x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, delta n w ^ 2
def center (y z x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, hits y z n ^ 2

lemma delta_bdd (n : ℕ) (w : ℝ) :
    BddAbove (Set.range (fun a : ℝ =>
      ((n.divisors.filter (fun d : ℕ => Real.log d ∈ Set.Ioc a (a+w))).card : ℝ))) := by
  refine ⟨tau n,?_⟩
  rintro _ ⟨a,rfl⟩
  exact Nat.cast_le.mpr (card_filter_le _ _)

lemma delta_nn (n : ℕ) (w : ℝ) : 0 ≤ delta n w := by
  exact (Nat.cast_nonneg _).trans (le_ciSup (delta_bdd n w) 0)

theorem delta_mono {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (w : ℝ) :
    delta m w ≤ delta n w := by
  apply ciSup_le
  intro a
  apply le_trans _ (le_ciSup (delta_bdd n w) a)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (Nat.divisors_subset_of_dvd hn hd)))

lemma mem_band {d : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : d ∈ band y z) :
    y < d ∧ (d:ℝ) ≤ z :=
  ⟨(Nat.floor_lt hy).mp (mem_Ioc.mp hd).1,(Nat.le_floor_iff hz).mp (mem_Ioc.mp hd).2⟩

lemma hits_le {y z w : ℝ} (hy : 0 < y) (hz : 0 < z) (hw : Real.log z - Real.log y = w)
    {n : ℕ} (hn : n ≠ 0) : hits y z n ≤ delta n w := by
  apply le_trans _ (le_ciSup (delta_bdd n w) (Real.log y))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨h,hd⟩ := mem_filter.mp hd
  obtain ⟨hl,hr⟩ := mem_band hy.le hz.le h
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩, Real.log_lt_log hy hl,?_⟩
  rw [← hw,add_sub_cancel]
  exact Real.log_le_log (hy.trans hl) hr

theorem center_le {y z w : ℝ} (hy : 0 < y) (hz : 0 < z) (hw : Real.log z - Real.log y = w)
    (x : ℝ) : center y z x ≤ squareSum w x := by
  refine sum_le_sum fun n hn => pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hits_le hy hz hw (Nat.ne_of_gt (mem_Icc.mp hn).1)) _

lemma hits_square (y z : ℝ) (n : ℕ) : hits y z n ^ 2 =
    ∑ d ∈ band y z, ∑ e ∈ band y z, if d.lcm e ∣ n then (1:ℝ) else 0 := by
  rw [hits,← sum_boole,sq,Finset.sum_mul]
  apply sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hd : d ∣ n <;> simp [Nat.lcm_dvd_iff,hd]

theorem center_lcm (y z : ℝ) {x : ℝ} (hx : 0 ≤ x) : center y z x =
    ∑ d ∈ band y z, ∑ e ∈ band y z, (⌊x/(d.lcm e)⌋₊:ℝ) := by
  unfold center
  simp_rw [hits_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter,multiples (Nat.lcm_pos (band_pos hd) (band_pos he)) hx]
  simp [Nat.card_Icc]

theorem center_round {y z x : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x*lcmSum y z - z^2 ≤ center y z x := by
  have b : ((band y z).card:ℝ) ≤ z := by
    rw [band,Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hz)
  rw [center_lcm y z hx]
  apply (sub_le_sub_left (pow_le_pow_left₀ (by positivity) b 2) _).trans
  rw [lcmSum,Finset.mul_sum,sq]
  have h : ((band y z).card:ℝ)*(band y z).card =
      ∑ _d ∈ band y z, ∑ _e ∈ band y z, (1:ℝ) := by simp
  rw [h,← sum_sub_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [mul_one_div]
  exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le

theorem center_bound {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) (hw : 2 ≤ Real.log z - Real.log y) :
    z^2 * ((6/Real.pi^2) * (Real.log y - 1) * (Real.log z - Real.log y - 2)^2) - z^2 ≤
      center y z (z^2) :=
  (sub_le_sub (mul_le_mul_of_nonneg_left (lcm_lower hy hyz hw) (sq_nonneg z)) le_rfl).trans
    (center_round (sq_nonneg z) (zero_le_one.trans (hy.trans hyz)))

#print axioms delta_mono
#print axioms center_lcm
#print axioms center_bound

end CenterWindow
