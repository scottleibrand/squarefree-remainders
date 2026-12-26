import RamanujanSieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Lower bounds for the mass of the available Ramanujan sums.
For a modulus formed from r different prime squares the loss is at most
a factor 4(r+1) compared with the harmonic sum. -/
namespace ShortSieve
open Finset Real
noncomputable section
open scoped Classical

def Down (S : Finset ℕ) :=
  ∀ n ∈ S, 0 < n ∧ ∀ k, k ∣ n → k ∈ S

def sq (R : ℕ) := (Ioc 0 R).filter Squarefree
def good (R : ℕ) (s : Finset ℕ) := (sq R).filter (fun d => ∀ p ∈ s, ¬ p ∣ d)

theorem mass_nn (S : Finset ℕ) : 0 ≤ mass S := sum_nonneg (by intros;positivity)

theorem interval_down (R : ℕ) : Down (Ioc 0 R) := by
  intro n hn
  obtain ⟨lo,up⟩ := mem_Ioc.mp hn
  exact ⟨lo,fun k d => mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos d lo,(Nat.le_of_dvd lo d).trans up⟩⟩

theorem good_down (R : ℕ) (s : Finset ℕ) : Down (good R s) := by
  intro n hn
  obtain ⟨mem,co⟩ := mem_filter.mp hn
  obtain ⟨h,sf⟩ := mem_filter.mp mem
  have b := interval_down R n h
  refine ⟨b.1,?_⟩
  intro k d
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨b.2 k d, Squarefree.squarefree_of_dvd d sf⟩,
    fun p hp pd => co p hp (pd.trans d)⟩

theorem multiples {S : Finset ℕ} (down : Down S) {q : ℕ} (hq : 0 < q) :
    mass (S.filter (fun n => q ∣ n)) ≤ 1/(q:ℝ) * mass S := by
  rw [mass,mass,mul_sum]
  apply sum_le_sum_of_injOn (fun n => n/q)
  · intro n hn m hm he
    have a := Nat.div_mul_cancel (mem_filter.mp hn).2
    have b := Nat.div_mul_cancel (mem_filter.mp hm).2
    change n/q=m/q at he
    exact a.symm.trans ((congrArg (· * q) he).trans b)
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨mem,d⟩ := mem_filter.mp hn
    exact (down n mem).2 _ (Nat.div_dvd_of_dvd d)
  · intro n hn
    have d := (mem_filter.mp hn).2
    rw [div_mul_div_comm,one_mul,← Nat.cast_mul,Nat.mul_div_cancel' d]
  intros;positivity

theorem harmonic_mass {R : ℕ} (hr : 0 < R) : log (R:ℝ) ≤ mass (Ioc 0 R) := by
  have h := log_add_one_le_harmonic R
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  apply le_trans (log_le_log (by positivity : 0 < (R:ℝ))
    (show (R:ℝ) ≤ ↑(R+1 : ℕ) by exact_mod_cast Nat.le_succ R))
  apply h.trans_eq
  rw [show Ioc 0 R = Icc 1 R by ext; simp;omega]
  simp only [mass,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem no_squares (R : ℕ) :
    ∑ k ∈ Ioc 1 R, ShiftGap.wt k ≤ 3/4 := by
  have sub : Ioc 1 R ⊆ insert 2 (Ioc 2 R) := by
    intro k hk
    simp only [mem_insert,mem_Ioc] at *
    omega
  calc
    _ ≤ ∑ k ∈ insert 2 (Ioc 2 R), ShiftGap.wt k :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;unfold ShiftGap.wt;positivity)
    _ = ShiftGap.wt 2 + ∑ k ∈ Ioc 2 R, ShiftGap.wt k := sum_insert (by simp)
    _ ≤ ShiftGap.wt 2 + 1/(2:ℝ) := add_le_add le_rfl (by exact_mod_cast ShiftGap.tail 2 R (by decide))
    _ = _ := by norm_num [ShiftGap.wt]

theorem squarefree_mass (R : ℕ) : mass (Ioc 0 R) ≤ 4 * mass (sq R) := by
  let bad := (Ioc 0 R).filter (fun n => ¬Squarefree n)
  have part : mass (sq R) + mass bad = mass (Ioc 0 R) :=
    sum_filter_add_sum_filter_not ..
  have ub : mass bad ≤ 3/4 * mass (Ioc 0 R) := by
    calc
      _ ≤ ∑ n ∈ bad, ∑ k ∈ Ioc 1 R, (if k^2 ∣ n then 1/(n:ℝ) else 0) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨rng,no⟩ := mem_filter.mp hn
        obtain ⟨lo,hi⟩ := mem_Ioc.mp rng
        rw [Nat.squarefree_iff_prime_squarefree] at no
        push Not at no
        obtain ⟨p,pr,d⟩ := no
        rw [← pow_two] at d
        have up := ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) p).trans (Nat.le_of_dvd lo d)).trans hi
        rw [← sum_filter]
        exact single_le_sum (f:=fun _ => 1/(n:ℝ)) (by intros;positivity)
          (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.one_lt,up⟩,d⟩)
      _ = ∑ k ∈ Ioc 1 R, mass (bad.filter (fun n => k^2 ∣ n)) := by
        rw [sum_comm];simp only [mass,sum_filter]
      _ ≤ ∑ k ∈ Ioc 1 R, ShiftGap.wt k * mass (Ioc 0 R) := by
        apply sum_le_sum
        intro k hk
        have k0 : 0 < k := lt_trans (by decide) (mem_Ioc.mp hk).1
        have ub := multiples (interval_down R) (Nat.pow_pos (n:=2) k0)
        rw [Nat.cast_pow] at ub
        apply le_trans _ ub
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ (filter_subset _ _)
        intros;positivity
      _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (no_squares R) (mass_nn _)
  linarith

theorem sieve_out (R : ℕ) (s : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (1 - 1/(p:ℝ))*mass (good R s) ≤ mass (good R (insert p s)) := by
  have eq : (good R s).filter (fun n => ¬ p ∣ n) = good R (insert p s) := by
    ext n
    simp only [good,mem_filter,forall_mem_insert]
    tauto
  have add : mass ((good R s).filter (fun n => p ∣ n)) +
      mass ((good R s).filter (fun n => ¬ p ∣ n)) = mass (good R s) :=
    sum_filter_add_sum_filter_not ..
  rw [eq] at add
  linarith [multiples (good_down R s) hp]

theorem remove_primes (R : ℕ) (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    mass (sq R) ≤ ((s.card:ℝ)+1) * mass (good R s) := by
  induction s using Finset.induction_on_max with
  | empty => simp [good]
  | insert p s hi ih =>
    have old : ∀ q ∈ s, q.Prime := fun q hq => pr q (mem_insert_of_mem hq)
    have hp := (pr p (mem_insert_self ..)).two_le
    have sub : s ⊆ Ioo 1 p := fun q hq => mem_Ioo.mpr ⟨(old _ hq).one_lt,hi q hq⟩
    have card := card_le_card sub
    rw [Nat.card_Ioo] at card
    have ne : p ∉ s := fun he => (hi p he).false
    rw [card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]
    have le : (s.card:ℝ)+1+1 ≤ p := by exact_mod_cast (show s.card+1+1 ≤ p by omega)
    have p0 : 0 < (p:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
    have a : (s.card:ℝ)+1 ≤ (s.card+1+1)*(1-1/(p:ℝ)) := by
      field_simp
      linarith
    apply (ih old).trans
    apply (mul_le_mul_of_nonneg_right a (mass_nn _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sieve_out R s (by omega)) (by positivity)

theorem good_primes (R : ℕ) (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    Good (good R s) R (ShiftGap.modulus s) := by
  intro d hd
  obtain ⟨mem,co⟩ := mem_filter.mp hd
  obtain ⟨h,sf⟩ := mem_filter.mp mem
  exact ⟨mem_Ioc.mp h,sf,Nat.Coprime.prod_left
    (fun p hp => ((pr p hp).coprime_iff_not_dvd.mpr (co p hp)).pow_left 2)⟩

theorem one_mass {R : ℕ} (hr : 0 < R) (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    1 ≤ mass (good R s) := by
  have mem : 1 ∈ good R s := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hr⟩,squarefree_one⟩,
    fun p hp => (pr p hp).not_dvd_one⟩
  simpa [mass] using single_le_sum (f:=fun d : ℕ => 1/(d:ℝ)) (by intros;positivity) mem

theorem enough_mass {R : ℕ} (hr : 0 < R) (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    log (R:ℝ) ≤ 4 * ((s.card:ℝ)+1) * mass (good R s) := by
  rw [mul_assoc]
  exact (harmonic_mass hr).trans ((squarefree_mass R).trans
    (mul_le_mul_of_nonneg_left (remove_primes R s pr) (by norm_num)))

/-- A simple finite bound. The target class need not be coprime to its modulus. -/
theorem prime_ap {R X a : ℕ} (hr : 1 < R) (s : Finset ℕ) (pr : ∀ p ∈ s, ShiftGap.Allowed p)
    {V : Finset ℕ} (inClass : ∀ n ∈ V, n ∈ prog X (ShiftGap.modulus s) a)
    (prime : ∀ n ∈ V, n.Prime) :
    (V.card:ℝ) ≤ R + X / (ShiftGap.modulus s:ℝ) *
      (4*((s.card:ℝ)+1)/log (R:ℝ)) + (R:ℝ)^4 := by
  have pr' : ∀ p ∈ s, p.Prime := fun p hp => (pr p hp).1
  have r0 : 0 < R := by omega
  have one := one_mass r0 s pr'
  have lp := log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
  apply le_trans (sieved a (ShiftGap.mod_pos pr) (good_primes R s pr') inClass prime one)
  apply add_le_add_left
  apply add_le_add_right
  rw [div_eq_mul_one_div (X / (ShiftGap.modulus s:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by linarith) lp,one_mul]
  exact enough_mass r0 s pr'

end
end ShortSieve
