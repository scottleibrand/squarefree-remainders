import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries

/-! Reuse the elementary first Mertens estimate from our second moment proof
(LogSum, Higher, MertensOne), with no dependence on the divisor asymptotic. -/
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
end DivisorMean
end
/-! A convergent majorant for the contribution from nontrivial prime powers. -/
open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace DivisorMean

def logTail (n : ℕ) := Real.log n / (n:ℝ)^2

lemma logSummable : Summable logTail := by
  have h := Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)
  apply Summable.of_nonneg_of_le _ _ (h.mul_left 2)
  · intro n
    by_cases hn : n = 0
    · simp [hn,logTail]
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_nonneg (Real.log_nonneg h1) (sq_nonneg _)
  · intro n
    by_cases hn : n = 0
    · simp [hn,logTail]
    have hp : (0:ℝ) < n := by positivity
    have hl := Real.log_le_rpow_div hp.le (show (0:ℝ)<1/2 by norm_num)
    unfold logTail
    refine (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_
    have he : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(3/2:ℝ) = (n:ℝ)^2 := by
      rw [← Real.rpow_add hp, show (1:ℝ)/2+3/2=2 by norm_num,Real.rpow_two]
    field_simp
    nlinarith only [he]

def major (t : ℕ × ℕ) : ℝ :=
  (16 * logTail t.1) * ((t.2:ℝ)^3 * (1/2:ℝ)^t.2)

lemma logTail_nn (n : ℕ) : 0 ≤ logTail n := by
  by_cases hn : n = 0
  · simp [hn,logTail]
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_nonneg (Real.log_nonneg h1) (sq_nonneg _)

lemma major_nn (t : ℕ × ℕ) : 0 ≤ major t :=
  mul_nonneg (mul_nonneg (by norm_num) (logTail_nn _)) (by positivity)

lemma major_sum : Summable major :=
  (logSummable.mul_left 16).mul_of_nonneg
    (summable_pow_mul_geometric_of_norm_lt_one 3 (r := (1/2:ℝ)) (by norm_num))
    (fun i => mul_nonneg (by norm_num) (logTail_nn i)) (fun i => by dsimp; positivity)

def excess : ℝ := ∑' t, major t

lemma excess_nn : 0 ≤ excess := tsum_nonneg major_nn

def high (n : ℕ) := IsPrimePow n ∧ ¬n.Prime
lemma high_iff (n : ℕ) : high n ↔ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = n := by
  constructor
  · rintro ⟨⟨p,k,hp,hk,rfl⟩,hn⟩
    have h : k ≠ 1 := fun he => hn (by simpa [he] using hp.nat_prime)
    exact ⟨p,k,hp.nat_prime, by omega,rfl⟩
  · rintro ⟨p,k,hp,hk,rfl⟩
    refine ⟨⟨p,k,Nat.prime_iff.mp hp,by omega,rfl⟩,fun h => ?_⟩
    have hd : (p^k).minFac = p := hp.pow_minFac (by omega)
    rw [h.minFac_eq] at hd
    have ht := Nat.pow_lt_pow_right hp.one_lt (show 1 < k by omega)
    rw [pow_one, hd] at ht
    exact lt_irrefl _ ht

lemma major_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ((k:ℝ)+1)^2 * Real.log (↑(p^k):ℝ) / (↑(p^k):ℝ) ≤ major (p,k) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have pl := Real.log_nonneg (show 1 ≤ (p:ℝ) by linarith)
  have hp0 : (0:ℝ) < p := by linarith
  have bound : (p:ℝ)^2 * (2:ℝ)^k ≤ 4 * (p:ℝ)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 j)
      (sq_nonneg (p:ℝ))]
  have b : ((k:ℝ)+1)^2 ≤ 4 * (k:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1)
      (by linarith : (k:ℝ)+1 ≤ 2*k) 2]
  simp only [Nat.cast_pow,Real.log_pow,major,logTail,div_pow,one_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul b bound (by positivity) (by positivity)) pl]

lemma high_sum {s : Finset ℕ} {f : ℕ → ℝ} (hs : ∀ n ∈ s, high n)
    (hf : ∀ p k : ℕ, p.Prime → 2 ≤ k →
      f (p^k) ≤ ((k:ℝ)+1)^2 * Real.log (↑(p^k):ℝ) / (↑(p^k):ℝ)) :
    ∑ n ∈ s, f n ≤ excess := by
  let g := fun n : ℕ => (n.minFac, Nat.log n.minFac n)
  have hg (n) (hn : n ∈ s) : (g n).1^(g n).2 = n ∧ f n ≤ major (g n) := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (high_iff n).mp (hs n hn)
    rw [show g (p^k) = (p,k) by simp [g,hp.pow_minFac (show k ≠ 0 by omega),Nat.log_pow hp.one_lt]]
    exact ⟨rfl,(hf p k hp hk).trans (major_le hp hk)⟩
  have hinj : Set.InjOn g (s : Set ℕ) := by
    intro m hm n hn he
    calc
      m = (g m).1^(g m).2 := (hg m hm).1.symm
      _ = (g n).1^(g n).2 := by rw [he]
      _ = n := (hg n hn).1
  have := major_sum.sum_le_tsum (s.image g) (fun t _ => major_nn t)
  rw [sum_image hinj] at this
  exact (sum_le_sum fun n hn => (hg n hn).2).trans this
end DivisorMean
end
open Filter Topology Finset ArithmeticFunction

noncomputable section
namespace DivisorMean

def lc : ℝ := Real.log 4 + 4
theorem lc0 : 0 ≤ lc := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

lemma psi_bound {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n) ≤ lc * x := by
  rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp; omega]
  exact Chebyshev.psi_le_const_mul_self hx

lemma log_sum_squeeze {n : ℕ} (hn : 1 ≤ n) :
    n*Real.log n - n ≤ ∑ i ∈ Icc 1 n, Real.log i ∧
    (∑ i ∈ Icc 1 n, Real.log i) ≤ n*Real.log n := by
  constructor
  · have mon : MonotoneOn Real.log (Set.Icc (↑(1:ℕ)) (n:ℝ)) :=
      fun a ha b _ le => Real.log_le_log (by have := ha.1; norm_num at this; linarith) le
    have h := MonotoneOn.integral_le_sum_Ico hn mon
    rw [integral_log,Nat.cast_one, Real.log_one,mul_zero,sub_zero,
      sum_Ico_add' (fun i : ℕ => Real.log i) 1 n 1] at h
    have eq : Icc 1 n = Ico 1 (n+1) := by ext; simp
    rw [eq,← sum_Ico_consecutive (f := fun a : ℕ => Real.log a) (n := 1+1)
      (by decide) (by omega)]
    rw [show (∑ a ∈ Ico (1:ℕ) (1+1), Real.log a) = 0 by simp]
    linarith
  · have h := sum_le_sum (s := Icc 1 n) (f := fun i : ℕ => Real.log i)
      (g := fun _ => Real.log n) (fun i hi => Real.log_le_log
        (by have := (mem_Icc.mp hi).1; positivity) (by exact_mod_cast (mem_Icc.mp hi).2))
    simpa [Nat.card_Icc] using h

def mang (n : ℕ) := ∑ i ∈ Icc 1 n, vonMangoldt i / i

lemma mang_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - 1 ≤ mang n ∧ mang n ≤ Real.log n + lc := by
  have hp : (0:ℝ) < n := by positivity
  have hl := summ_mul vonMangoldt Z hp.le
  rw [show vonMangoldt*Z = ArithmeticFunction.log from vonMangoldt_mul_zeta,
    summ, Nat.floor_natCast] at hl
  simp_rw [log_apply,summ_z] at hl
  have h := log_sum_squeeze hn
  have psi := psi_bound hp.le
  rw [Nat.floor_natCast] at psi
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp
  all_goals unfold mang; rw [sum_mul]
  · rw [sub_mul,one_mul,mul_comm]
    refine h.1.trans ?_
    rw [hl]
    refine sum_le_sum fun i _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) vonMangoldt_nonneg
  · have hm := add_le_add h.2 psi
    rw [hl,← sum_add_distrib] at hm
    rw [add_mul,mul_comm (Real.log _)]
    refine le_trans (sum_le_sum ?_) hm
    intro i _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    simpa [mul_add] using mul_le_mul_of_nonneg_left
      (Nat.lt_floor_add_one ((n:ℝ)/i)).le (vonMangoldt_nonneg (n := i))

def ps (x : ℝ) := (Icc 1 ⌊x⌋₊).filter Nat.Prime
def first (x : ℝ) := ∑ p ∈ ps x, Real.log p / p

theorem prime_diff (x : ℝ) : first x ≤ mang ⌊x⌋₊ ∧ mang ⌊x⌋₊ ≤ first x + excess := by
  classical
  have id : first x = ∑ n ∈ ps x, vonMangoldt n / n := by
    apply sum_congr rfl
    intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [id,ps,mang,← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun n _ => div_nonneg vonMangoldt_nonneg
      (Nat.cast_nonneg _))
  apply add_le_add le_rfl
  rw [← sum_filter_of_ne (p := IsPrimePow)]
  · refine high_sum (fun n hn => ?_) ?_
    · exact ⟨(mem_filter.mp hn).2,(mem_filter.mp (mem_filter.mp hn).1).2⟩
    intro p k hp hk
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h0 : 1 ≤ (↑(p^k):ℝ) := by exact_mod_cast Nat.one_le_pow k _ hp.pos
    exact div_le_div_of_nonneg_right
      (vonMangoldt_le_log.trans (le_mul_of_one_le_left (Real.log_nonneg h0)
        (one_le_pow₀ (by linarith)))) (by positivity)
  · intro n _ h
    by_contra bad
    simp [vonMangoldt_apply, bad] at h

def errC := lc + 2 + excess
lemma errC0 : 0 ≤ errC := add_nonneg (add_nonneg lc0 (by norm_num)) excess_nn

theorem first_bound {x : ℝ} (hx : 1 ≤ x) : |first x - Real.log x| ≤ errC := by
  have hp := zero_lt_one.trans_le hx
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le h1
  have hlog := Real.log_le_log hn0 (Nat.floor_le hp.le)
  have hdiff : Real.log x - Real.log ⌊x⌋₊ ≤ 1 := by
    rw [← Real.log_div hp.ne' hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hn0]
    linarith [Nat.lt_floor_add_one x]
  unfold errC
  rw [abs_le]
  constructor <;> linarith [(prime_diff x).1,(prime_diff x).2,
    (mang_bound hn).1,(mang_bound hn).2,excess_nn,lc0]
end DivisorMean
end
