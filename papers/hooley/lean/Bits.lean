import Leading
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open Filter Topology
noncomputable section
namespace DeltaLimit
def bit (u t : ℝ) := (1 + phase (-t) u) / 2
def bits (p : ℕ → ℝ) (u : ℝ) := ∏' j, bit u (p j)

lemma bit_norm (u t) : ‖bit u t‖ ≤ 1 := by
  unfold bit
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, phase, wave_one]
  norm_num

lemma displacement (u t : ℝ) : ‖phase (-t) u - 1‖ ≤ |2*Real.pi*u| * |t| := by
  have h := (wave_dist (2*Real.pi*u*(-t)) 0).trans (min_le_right _ _)
  rw [sub_zero, abs_mul, abs_neg, show wave 0 = 1 by simp [wave]] at h
  exact h

lemma bits_limit {p : ℕ → ℝ} (hs : HasSum p 1) (u : ℝ) :
    Tendsto (fun J => ∏ j ∈ Finset.range J, bit u (p j)) atTop (𝓝 (bits p u)) := by
  apply Multipliable.tendsto_prod_tprod_nat
  have sm : Summable (fun i => ‖bit u (p i) - 1‖) := by
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _)
      _ (hs.summable.abs.mul_left |2*Real.pi*u|)
    intro i
    rw [show bit u (p i) - 1 = (phase (-(p i)) u - 1)/2 by unfold bit; ring,
      norm_div, Complex.norm_ofNat]
    exact (half_le_self (norm_nonneg _)).trans (displacement _ _)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable
    (f := fun i => bit u (p i) - 1) sm

lemma tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < tau n := by
  have := Finset.card_pos.mpr (show n.divisors.Nonempty from
    ⟨1, Nat.one_mem_divisors.mpr hn⟩)
  unfold tau
  positivity

lemma strip_prime {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hc : p.Coprime n)
    (l u : ℝ) : phi (p*n) l u = phi n l u * bit u (Real.log p*l) := by
  have inj : Function.Injective (fun d => p*d) :=
    fun a b he => Nat.eq_of_mul_eq_mul_left hp.pos he
  have dis : Disjoint n.divisors (n.divisors.image fun d => p*d) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hp.coprime_iff_not_dvd.mp hc) ((dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors ha))
  have card : (p*n).divisors.card = 2*n.divisors.card := by
    rw [hc.card_divisors_mul, hp.divisors]
    simp [hp.ne_one.symm]
  have ds : n.divisors ∪ n.divisors.image (fun d => p*d) = (p*n).divisors := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hp.ne_zero hn⟩
      rcases Finset.mem_union.mp ha with h|h
      · exact (Nat.dvd_of_mem_divisors h).trans (dvd_mul_left n p)
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
    · rw [card, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, two_mul]
  have fac : (∑ d ∈ n.divisors, phase (-Real.log (↑(p*d):ℝ)*l) u) =
      (∑ d ∈ n.divisors, phase (-Real.log d*l) u)*phase (-(Real.log p*l)) u := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have := Nat.pos_of_mem_divisors hd
    have := hp.pos
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    unfold phase wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have tc : tau (p*n) = 2*tau n := by unfold tau; rw [card]; push_cast; rfl
  unfold phi bit
  rw [tc, ← ds, Finset.sum_union dis, Finset.sum_image inj.injOn, fac]
  push_cast
  ring

lemma rest {n : ℕ} (hn : n ≠ 0) {l : ℝ} (hl : 0 ≤ l) (u : ℝ) :
    ‖phi n l u - 1‖ ≤ |2*Real.pi*u| * (Real.log n*l) := by
  have ht := tau_pos hn
  have id : phi n l u - 1 = (↑((tau n)⁻¹) : ℂ) *
      (∑ d ∈ n.divisors, (phase (-Real.log d*l) u - 1)) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const,nsmul_eq_mul,mul_one]
    have ht' : (tau n:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    unfold phi
    rw [Complex.ofReal_inv, show (↑n.divisors.card:ℂ) = ↑(tau n) by unfold tau; simp,
      inv_mul_cancel₀ ht']
  rw [id,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  have bd (d : ℕ) (hd : d ∈ n.divisors) :
      ‖phase (-Real.log d*l) u - 1‖ ≤ |2*Real.pi*u| * (Real.log n*l) := by
    have hd1 := Nat.pos_of_mem_divisors hd
    have hd2 : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
    rw [neg_mul]
    refine (displacement _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (Real.log_nonneg hd2) hl)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.divisor_le hd)) hl) (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum bd) (by positivity)).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,show (↑n.divisors.card : ℝ) = tau n by rfl,
    inv_mul_cancel₀ ht.ne',one_mul]
end DeltaLimit
