import CenterShare

/-! The central pair count misses every multiple of a large prime.
No two such primes ever charge the same integer. -/
open Finset Real
noncomputable section
namespace CenterWindow
open DeltaLimit

variable {t w b : ℝ} {n p : ℕ}

lemma large_gt (hp : p ∈ large (t+w) b) : exp (t+w) < p :=
  (lt_log_iff_exp_lt (by exact_mod_cast (large_iff.mp hp).1.pos)).mp (large_iff.mp hp).2.1

lemma no_prod (hn : n ∈ Icc 1 ⌊cut t⌋₊) (hp : p ∈ large (t+w) b)
    {d : ℕ} (hd : exp (t-w) < d) : ¬ p*d ∣ n := by
  intro h
  have e : (p:ℝ) * d ≤ cut t := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1 h)).trans
      ((Nat.le_floor_iff (cut_pos _).le).mp (mem_Icc.mp hn).2)
  have u := mul_lt_mul_of_pos_right (large_gt hp) ((exp_pos _).trans hd)
  have r := mul_lt_mul_of_pos_left hd (exp_pos (t+w))
  have z := (r.trans u).trans_le e
  rw [← exp_add,show t+w+(t-w)=2*t by ring,cut_eq] at z
  exact lt_irrefl _ z

theorem missed (hw : 0 ≤ w) (hn : n ∈ Icc 1 ⌊cut t⌋₊)
    (hp : p ∈ large (t+w) b) (hpn : p ∣ n) :
    hits (exp (t-w)) (exp t) n = 0 := by
  rw [hits,filter_eq_empty_iff.mpr,card_empty,Nat.cast_zero]
  intro d h hd
  obtain ⟨hl,hr⟩ := mem_band (exp_pos _).le (exp_pos _).le h
  have hlt : (d:ℝ) < p :=
    (hr.trans (exp_le_exp.mpr (le_add_of_nonneg_right hw))).trans_lt (large_gt hp)
  have e : ¬ p ∣ d := fun hpd => hlt.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (band_pos h) hpd))
  have hc := (large_iff.mp hp).1.coprime_iff_not_dvd.mpr e
  exact no_prod hn hp hl (hc.mul_dvd_of_dvd_of_dvd hpn hd)

lemma at_most_one (hw : 0 ≤ w) (hn : n ∈ Icc 1 ⌊cut t⌋₊) (b : ℝ) :
    ((large (t+w) b).filter (fun p => p ∣ n)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  by_contra hne
  have e : exp (t-w) < q :=
    (exp_le_exp.mpr (by linarith : t-w ≤ t+w)).trans_lt (large_gt hq)
  have hc := (Nat.coprime_primes (large_iff.mp hp).1 (large_iff.mp hq).1).mpr hne
  exact no_prod hn hp e (hc.mul_dvd_of_dvd_of_dvd hp' hq')

def spare (w t : ℝ) (n : ℕ) : ℝ := delta n w ^ 2 - hits (exp (t-w)) (exp t) n ^ 2

lemma spare_nn (w : ℝ) (hn : n ∈ Icc 1 ⌊cut t⌋₊) : 0 ≤ spare w t n := by
  have e : log (exp t) - log (exp (t-w)) = w := by rw [log_exp,log_exp]; ring
  apply sub_nonneg.mpr
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hits_le (exp_pos _) (exp_pos _) e (Nat.ne_of_gt (mem_Icc.mp hn).1)) _

lemma paid (hw : 0 ≤ w) (hp : p ∈ large (t+w) b) :
    squareSum w (cut t/p) ≤ ∑ n ∈ Icc 1 ⌊cut t⌋₊ with p ∣ n, spare w t n := by
  have hp0 := (large_iff.mp hp).1.pos
  rw [multiples hp0 (cut_pos _).le]
  refine sum_le_sum fun m hm => ?_
  have hn := Nat.mul_pos hp0 (show 0 < m from (mem_Icc.mp hm).1)
  have hmem := mem_Icc.mpr ⟨hn,(div_floor (cut_pos t).le hp0).mp (mem_Icc.mp hm).2⟩
  rw [spare,missed hw hmem hp (dvd_mul_right _ _),sq (0:ℝ),zero_mul,sub_zero]
  exact pow_le_pow_left₀ (delta_nn _ _) (delta_mono hn.ne' (dvd_mul_left _ _) _) _

theorem separate (hw : 0 ≤ w) (t b : ℝ) :
    center (exp (t-w)) (exp t) (cut t) +
      (∑ p ∈ large (t+w) b, squareSum w (cut t/p)) ≤ squareSum w (cut t) := by
  apply le_sub_iff_add_le'.mp
  rw [squareSum,center,← sum_sub_distrib]
  refine (sum_le_sum fun p (hp : p ∈ large (t+w) b) => paid hw hp).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (spare_nn _ hn) (by exact_mod_cast at_most_one hw hn b)

#print axioms missed
#print axioms at_most_one
#print axioms separate

end CenterWindow
