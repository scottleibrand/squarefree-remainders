import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Squarefree translates. Stand-alone proof of matching growth exponents.
See Translate.square_fast and Translate.square_counterexample for k = 2,
Translate.fast and Translate.slow_example for general k ≥ 2. -/

namespace PowerSieve
open Finset Real
open scoped Classical
noncomputable section

def Free (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p^k ∣ n

theorem two {n : ℕ} : Free 2 n ↔ Squarefree n := by
  simp only [Free,Nat.squarefree_iff_prime_squarefree,pow_two]

end
end PowerSieve

namespace ShiftGap
open Finset Real
open scoped Classical
noncomputable section

/-- A simple union bound for a set covered by a family of finite sets. -/
theorem coverCard {A S : Finset ℕ} (F : ℕ → Finset ℕ)
    (h : ∀ n ∈ A, ∃ q ∈ S, n ∈ F q) :
    (A.card : ℝ) ≤ ∑ q ∈ S, ((F q).card : ℝ) := by
  have sub : A ⊆ S.biUnion F := fun n hn => mem_biUnion.mpr (h n hn)
  have bd := (card_le_card sub).trans card_biUnion_le
  rw [← Nat.cast_sum]
  exact_mod_cast bd

def wt (q : ℕ) : ℝ := 1 / (q : ℝ)^2

theorem tail (y M : ℕ) (hy : 0 < y) :
    ∑ q ∈ Ioc y M, wt q ≤ 1 / (y : ℝ) := by
  by_cases le : y ≤ M
  · calc
      _ ≤ ∑ q ∈ Ico y M, (1/(q : ℝ) - 1/((q+1 : ℕ) : ℝ)) := by
        rw [show Ioc y M = Ico (y+1) (M+1) by ext; simp,
          ← sum_Ico_add' wt y M 1]
        apply sum_le_sum
        intro q hq
        have h := (mem_Ico.mp hq).1
        have hp : 0 < (q:ℝ) := by exact_mod_cast (hy.trans_le h)
        unfold wt
        push_cast
        field_simp
        linarith
      _ = 1/(y:ℝ) - 1/(M:ℝ) := by
        have step := sum_Ico_sub (fun i => 1 / (i : ℝ)) le
        simp only [sum_sub_distrib] at step ⊢
        linarith
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty (by omega : ¬y < M), sum_empty]
    positivity

end
end ShiftGap

namespace ShiftGap.Window
open Finset Real
open scoped Classical
noncomputable section

theorem log_root {x : ℝ} (hx : 0 ≤ x) : log x ≤ 2*√x := by
  have h := log_le_self (sqrt_nonneg x)
  rw [log_sqrt hx] at h
  linarith

theorem cheb {X : ℕ} (h : 128 ≤ X) :
    (X:ℝ) ≤ 4 * X.primeCounting * log X := by
  have x : 128 ≤ (X:ℝ) := by exact_mod_cast h
  have xp : 1 < (X:ℝ) := by linarith
  have largeLog := (div_le_iff₀ (log_pos xp)).mp (Chebyshev.pi_ge X)
  have small : log ((X:ℝ)+1) ≤ (X:ℝ)/4 := by
    apply (log_root (by positivity)).trans
    have rt : √((X:ℝ)+1) ≤ (X:ℝ)/8 := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith⟩
    linarith
  nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) X)]

end
end ShiftGap.Window

namespace WeightedGap
open Finset Real
open scoped Classical
noncomputable section

def ap (b N D z : ℕ) := (range N).filter (fun i => b+i ≡ z [MOD D])

/-- The discrepancy for one progression in a translated interval is at most one. -/
theorem apBounds (b N D z : ℕ) (hd : 0 < D) :
    N/(D:ℝ)-1 ≤ ((ap b N D z).card:ℝ) ∧
    ((ap b N D z).card:ℝ) ≤ N/(D:ℝ)+1 := by
  have upper : (ap b N D z).card ≤ (range (N/D+1)).card := by
    apply card_le_card_of_injOn (fun i => i/D)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj eq
    have h : i % D = j % D := Nat.ModEq.add_left_cancel' b
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    change i/D=j/D at eq
    calc
      _ = i%D+D*(i/D) := (Nat.mod_add_div ..).symm
      _ = j%D+D*(j/D) := by rw [eq,h]
      _ = _ := Nat.mod_add_div ..
  let u := z+b*(D-1)
  have hu : b+u ≡ z [MOD D] := by
    have h : b+u=z+b*D := by unfold u;rw [Nat.mul_sub,Nat.mul_one];have := Nat.le_mul_of_pos_right b hd;omega
    rw [h]
    exact Nat.add_mul_mod_self_right ..
  have lower : (range (N/D)).card ≤ (ap b N D z).card := by
    apply card_le_card_of_injOn (fun i => u%D+D*i)
    · intro i hi
      have hs := mem_range.mp hi
      have hl := Nat.mul_le_mul_left D (show i+1 ≤ N/D from hs)
      rw [Nat.mul_add, Nat.mul_one] at hl
      have hh := Nat.mod_lt u hd
      have := Nat.mul_div_le N D
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change u%D+D*i < N; omega),?_⟩
      have eq : u%D+D*i ≡ u [MOD D] := by
        change (u%D+D*i)%D = u%D
        rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
      exact (eq.add_left b).trans hu
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [card_range] at upper lower
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    have : N ≤ ((ap b N D z).card+1)*D :=
      (Nat.lt_div_mul_add hd).le.trans (by rw [Nat.add_mul,Nat.one_mul];gcongr)
    exact_mod_cast this
  · exact (Nat.cast_le.mpr upper).trans (by rw [Nat.cast_add,Nat.cast_one];gcongr;exact Nat.cast_div_le)

/-- The error recurrence. The branches at a visited prime have total weight
equal to the local excluded mass. Each branch consumes one error level. -/
theorem errorStep {ι : Type} {s : Finset ι} {k : ℕ} {x y u v Z : ℝ} {L : ℕ}
    {w g : ι → ℝ} (h :
      |x - Z * u| ≤ (1+(L:ℝ))^(k+1) + Z/4^(k+1)*v)
    (sub : ∀ c ∈ s, |g c - (Z * w c) * u| ≤
      (1+(L:ℝ))^k + (Z * w c)/4^k*v)
    (sum : ∑ c ∈ s, w c = y) :
    |(x - ∑ c ∈ s, g c) - Z*((1-y)*u)| ≤
    (1 + ((s.card + L : ℕ):ℝ))^(k+1) + Z/4^(k+1) * ((1+4*y)*v) := by
  have alg : (x - ∑ c ∈ s, g c) - Z*((1-y)*u) =
      (x - Z*u) - ∑ c ∈ s, (g c - Z*w c*u) := by
    rw [sum_sub_distrib,← sum_mul,← mul_sum,sum]
    ring
  have lhs : |∑ c ∈ s, (g c - Z*w c*u)| ≤
      s.card * (1+(L:ℝ))^k + Z*y/4^k*v := by
    apply le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum sub).trans_eq _)
    simp only [div_eq_mul_inv]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_mul,← mul_sum,sum]
  have fac : (1+(L:ℝ))^(k+1) + (s.card:ℝ)*(1+(L:ℝ))^k ≤
      (1+((s.card + L : ℕ):ℝ))^(k+1) := by
    push_cast
    rw [pow_succ, pow_succ]
    calc
      _ = (1+(L:ℝ))^k*(1+((s.card:ℝ)+L)) := by ring
      _ ≤ _ := by gcongr;linarith
  rw [alg]
  apply (abs_sub ..).trans
  apply (add_le_add h lhs).trans
  calc
    _ = ((1+(L:ℝ))^(k+1) + (s.card:ℝ)*(1+(L:ℝ))^k) +
      Z/4^(k+1)*((1+4*y)*v) := by rw [pow_succ (4:ℝ)];ring
    _ ≤ _ := by gcongr

theorem local_main {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    1 ≤ exp (2*x) * (1-x) := by
  calc
    1 ≤ (2*x+1) * (1-x) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)

theorem exp_three (n : ℕ) : exp (n:ℝ) ≤ (3:ℝ)^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  gcongr
  exact exp_one_lt_three.le

end
end WeightedGap

-- TranslateBase.lean
/-! Property Q for kth-power-free translates. The modulus at a prime p is
p^k. The shift and the translating integer are both positive. -/
namespace Translate
open Finset PowerSieve
open scoped Classical
noncomputable section

def Q (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ N : ℕ, ∃ n > N, ∀ a ∈ A, a < n → Free k (n+a)

def Admissible (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ a ∈ A, ¬ a ≡ b [MOD p^k]

def moduli (k : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p^k

abbrev Primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

variable {s : Finset ℕ} {k : ℕ}

lemma modpos (k : ℕ) (hs : Primes s) : 0 < moduli k s :=
  prod_pos (fun p hp => Nat.pow_pos (hs p hp).pos)

lemma cop (k : ℕ) (hs : Primes s) {q : ℕ} (pr : q.Prime) (fresh : q ∉ s) :
    Nat.Coprime (moduli k s) (q^k) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  exact fun p hp => ((Nat.coprime_primes pr (hs p hp)).mpr (fun e => fresh (e ▸ hp))).pow k k

lemma crt (k : ℕ) (hs : Primes s) (r : ℕ → ℕ) :
    ∃ a, ∀ p ∈ s, a ≡ r p [MOD p^k] := by
  obtain ⟨a,h⟩ := Nat.chineseRemainderOfFinset r (fun p => p^k) s
    (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr ne).pow k k)
  exact ⟨a,h⟩

lemma inherit {x y : ℕ} (eq : x ≡ y [MOD moduli k s]) {p : ℕ} (hp : p ∈ s) :
    x ≡ y [MOD p^k] := eq.of_dvd (dvd_prod_of_mem (fun q => q^k) hp)

lemma pile (hs : Primes s) {n : ℕ} (h : ∀ p ∈ s, p^k ∣ n) : moduli k s ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [moduli]
  | @insert p s out ih =>
    have ps : Primes s := fun q hq => hs q (mem_insert_of_mem hq)
    have c := cop k ps (hs p (mem_insert_self ..)) out
    rw [moduli,prod_insert out,mul_comm]
    exact c.mul_dvd_of_dvd_of_dvd (ih ps (fun q hq => h q (mem_insert_of_mem hq)))
      (h p (mem_insert_self ..))

lemma prime_small {p n X : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (pos : 0 < n) (div : p^k ∣ n) (upper : n ≤ X) : p ≤ Nat.sqrt X := by
  apply Nat.le_sqrt.mpr
  rw [← pow_two]
  exact (Nat.pow_le_pow_right hp.pos hk).trans ((Nat.le_of_dvd pos div).trans upper)

lemma two_tail {S : Finset ℕ} (hs : Primes S) :
    ∑ q ∈ S, ShiftGap.wt q ≤ 3/4 := by
  let M := ∑ q ∈ S, q
  have sub : S ⊆ insert 2 (Ioc 2 M) := by
    intro q hq
    have q2 := (hs q hq).two_le
    have m : q ≤ M := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
    exact mem_insert.mpr ((eq_or_lt_of_le q2).imp Eq.symm (fun h => mem_Ioc.mpr ⟨h,m⟩))
  apply (sum_le_sum_of_subset_of_nonneg sub (by intros;unfold ShiftGap.wt;positivity)).trans
  rw [sum_insert (by simp)]
  have h := ShiftGap.tail 2 M (by decide)
  norm_num [ShiftGap.wt] at h ⊢
  linarith

lemma upper_ap (N b z : ℕ) {D : ℕ} (dp : 0 < D) :
    ((WeightedGap.ap b N D z).card:ℝ) ≤ N/(D:ℝ)+1 :=
  (WeightedGap.apBounds b N D z dp).2

lemma ap_refine {D d z r : ℕ} (h : D.Coprime d) :
    ∃ a, ∀ n, (n ≡ z [MOD D] ∧ n ≡ r [MOD d]) ↔ n ≡ a [MOD D*d] := by
  obtain ⟨a,hz,hr⟩ := Nat.chineseRemainder h z r
  refine ⟨a,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun e => ⟨e.1.trans hz.symm,e.2.trans hr.symm⟩,
    fun e => ⟨e.1.trans hz,e.2.trans hr⟩⟩

end
end Translate

-- TranslateLift.lean
/-! An admissible residue assignment at a finite set of primes can be
represented by a k-free integer in a short specified range. -/
namespace Translate
open Finset PowerSieve WeightedGap
open scoped Classical
noncomputable section

variable {s : Finset ℕ} {k R : ℕ}

lemma lift_budget (hs : Primes s) (hk : 2 ≤ k) (b N a : ℕ)
    {t : Finset ℕ} (ht : Primes t) (sep : Disjoint s t)
    (all : ∀ i ∈ ap b N (moduli k s) a, ∃ q ∈ t, q^k ∣ b+i) :
    (N:ℝ)/(moduli k s) - 1 ≤ (N:ℝ)/(moduli k s)*(3/4) + t.card := by
  let D := moduli k s
  have dp : 0 < D := modpos k hs
  let A := ap b N D a
  let f (q : ℕ) := A.filter (fun i => q^k ∣ b+i)
  have card := ShiftGap.coverCard (A:=A) (S:=t) f (by
    intro i hi
    obtain ⟨q,hq,h⟩ := all i hi
    exact ⟨q,hq,mem_filter.mpr ⟨hi,h⟩⟩)
  have upper (q : ℕ) (hq : q ∈ t) :
      ((f q).card:ℝ) ≤ N/(D:ℝ) * ShiftGap.wt q + 1 := by
    have pr := ht q hq
    obtain ⟨z,eq⟩ := ap_refine (z:=a) (r:=0) (cop k hs pr (disjoint_right.mp sep hq))
    have same : f q = ap b N (D*q^k) z := by
      ext i
      simp only [f,A,D,ap,mem_filter,← Nat.modEq_zero_iff_dvd,← eq,and_assoc]
    rw [same]
    apply (upper_ap _ _ _ (Nat.mul_pos dp (Nat.pow_pos pr.pos))).trans
    apply add_le_add _ le_rfl
    rw [Nat.cast_mul,Nat.cast_pow,ShiftGap.wt,mul_one_div,div_div]
    have pos := pr.pos
    gcongr
    exact_mod_cast pos
  have sum := card.trans (sum_le_sum upper)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at sum
  exact ((apBounds b N D a dp).1.trans sum).trans
    (add_le_add (mul_le_mul_of_nonneg_left (two_tail ht) (by positivity)) le_rfl)

theorem lift (hs : Primes s) (hk : 2 ≤ k) (size : moduli k s ≤ R) (large : 16 ≤ R)
    (r : ℕ → ℕ) (non : ∀ p ∈ s, ¬ p^k ∣ r p) :
    ∃ a : ℕ, R^4 ≤ a ∧ a < 2*R^4 ∧ Free k a ∧ ∀ p ∈ s, a ≡ r p [MOD p^k] := by
  obtain ⟨z,hz⟩ := crt k hs r
  let t := (range (2*R^2+1)).filter (fun q => q.Prime ∧ q ∉ s)
  have pr : Primes t := fun q hq => (mem_filter.mp hq).2.1
  have sep : Disjoint s t := disjoint_right.mpr (fun _ h => (mem_filter.mp h).2.2)
  have rp : 0 < R := by omega
  by_contra! no
  have all : ∀ i ∈ ap (R^4) (R^4) (moduli k s) z, ∃ q ∈ t, q^k ∣ R^4+i := by
    intro i hi
    obtain ⟨h,eq⟩ := mem_filter.mp hi
    have small := mem_range.mp h
    have bound : R^4+i < 2*R^4 := by omega
    have ok (p : ℕ) (hp : p ∈ s) : R^4+i ≡ r p [MOD p^k] :=
      (inherit eq hp).trans (hz p hp)
    have nf : ¬ Free k (R^4+i) := by
      intro good
      obtain ⟨p,hp,fail⟩ := no _ (by omega : R^4 ≤ R^4+i) bound good
      exact fail (ok p hp)
    unfold Free at nf
    push Not at nf
    obtain ⟨q,hq,div⟩ := nf
    have sq := prime_small hk hq (by positivity) div bound.le
    have le := Nat.le_sqrt.mp sq
    have u : q ≤ 2*R^2 := by nlinarith [show 0 ≤ R^4 by positivity]
    have new : q ∉ s := fun h => non q h (Nat.modEq_zero_iff_dvd.mp ((ok q h).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr div)))
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,new⟩,div⟩
  have cnt : t.card ≤ 2*R^2+1 := (card_filter_le ..).trans_eq (card_range _)
  have budget := lift_budget hs hk _ _ _ pr sep all
  have dp := modpos k hs
  have big : (R:ℝ)^3 ≤ (↑(R^4:ℕ):ℝ)/moduli k s := by
    rw [le_div_iff₀ (by positivity),Nat.cast_pow,pow_succ (R:ℝ) 3]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (by positivity)
  have up : (t.card:ℝ) ≤ 2*(R:ℝ)^2+1 := by exact_mod_cast cnt
  have l : 16 ≤ (R:ℝ) := by exact_mod_cast large
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (R:ℝ)),
    show 16^2 ≤ (R:ℝ)^2 by gcongr]

end
end Translate

-- TranslatePack.lean
/-! Many simultaneous requirements per translate. One group of primes
costs at most Y^k entries, regardless of how many primes are in the group. -/
namespace Translate
open Finset PowerSieve
open scoped Classical
noncomputable section

def inBand (k R : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, R^4 ≤ a ∧ a < 2*R^4 ∧ Free k a

def slot (k i p : ℕ) := 1+i%(p^k-1)

variable {k P Y R : ℕ} {S : Finset ℕ}

lemma slot_limits (hk : 2 ≤ k) (i : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < slot k i p ∧ slot k i p < p^k := by
  have big := Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt
  have lt := Nat.mod_lt i (by omega : 0 < p^k-1)
  unfold slot
  omega

lemma missing_slot {n p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (small : p ≤ Y)
    (miss : ¬ p^k ∣ n) :
    ∃ i < Y^k, ∀ a, a ≡ slot k i p [MOD p^k] → p^k ∣ n+a := by
  let r := p^k - n%p^k
  have lt := Nat.mod_lt n (Nat.pow_pos hp.pos (n:=k))
  have nz : n%p^k ≠ 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have big := Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt
  have b := Nat.pow_le_pow_left small k
  have good : 0 < r ∧ r < p^k := by unfold r;omega
  refine ⟨r-1,by omega,?_⟩
  intro a eq
  have same : slot k (r-1) p = r := by
    rw [slot,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [same] at eq
  have v : n%p^k + r = p^k := Nat.add_sub_of_le lt.le
  apply Nat.modEq_zero_iff_dvd.mp
  have e := (Nat.mod_modEq n (p^k)).symm.add eq
  rw [v] at e
  exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem pack (hk : 2 ≤ k) (hs : Primes S) (small : ∀ p ∈ S, p ≤ Y)
    (cap : moduli k S ≤ R) (large : 16 ≤ R) :
    ∃ A : Finset ℕ, inBand k R A ∧ A.card ≤ Y^k ∧
      ∀ n, (∀ a ∈ A, Free k (n+a)) → ∀ p ∈ S, p^k ∣ n := by
  have each (i : ℕ) := lift hs hk cap large (slot k i) (by
    intro p hp d
    obtain ⟨l,h⟩ := slot_limits hk i (hs p hp)
    exact h.not_ge (Nat.le_of_dvd l d))
  choose f hf using each
  refine ⟨(range (Y^k)).image f,?_,card_image_le.trans_eq (card_range _),?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨(hf i).1,(hf i).2.1,(hf i).2.2.1⟩
  intro n ok p hp
  by_contra no
  obtain ⟨i,l,d⟩ := missing_slot hk (hs p hp) (small p hp) no
  exact ok _ (mem_image_of_mem f (mem_range.mpr l)) p (hs p hp) (d _ ((hf i).2.2.2 p hp))

theorem groups (hk : 2 ≤ k) (large : 16 ≤ R) (cap : (Y^k)^P ≤ R)
    (g : ℕ) (hs : Primes S) (small : ∀ p ∈ S, p ≤ Y) (many : S.card = g*P) :
    ∃ A : Finset ℕ, inBand k R A ∧ A.card ≤ g*Y^k ∧
      ∀ n, (∀ a ∈ A, Free k (n+a)) → ∀ p ∈ S, p^k ∣ n := by
  induction g generalizing S with
  | zero =>
    have empty : S = ∅ := card_eq_zero.mp (by simpa using many)
    exact ⟨∅,by simp [inBand,empty]⟩
  | succ g ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨s,sub,c⟩ := exists_subset_card_eq (show P ≤ S.card by omega)
    have bd : moduli k s ≤ R := by
      refine le_trans ?_ cap
      have h := prod_le_prod₀ (s:=s) (f:=fun p => p^k) (g:=fun _ => Y^k)
        (fun _ _ => Nat.zero_le _) (fun p hp => Nat.pow_le_pow_left (small p (sub hp)) _)
      rwa [prod_const,c] at h
    obtain ⟨A,act,len,cover⟩ := pack hk (fun p hp => hs p (sub hp))
      (fun p hp => small p (sub hp)) bd large
    obtain ⟨F,ok,size,forces⟩ := ih (S:=S \ s) (fun p hp => hs p (mem_sdiff.mp hp).1)
      (fun p hp => small p (mem_sdiff.mp hp).1) (by rw [card_sdiff_of_subset sub,c,many];omega)
    refine ⟨F ∪ A,fun a ha => (mem_union.mp ha).elim (ok a) (act a),?_,?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add size len)
    intro n all p hp
    by_cases h : p ∈ s
    · exact cover n (fun a ha => all a (mem_union.mpr (.inr ha))) p h
    exact forces n (fun a ha => all a (mem_union.mpr (.inl ha))) p (mem_sdiff.mpr ⟨hp,h⟩)

end
end Translate

-- TranslateStage.lean
/-! Finite stages for the sparse counterexample. Write u = s 2^s. There
are enough primes between 2^s and 1024 u for 32 groups. Their combined
kth-power product excludes a whole range of translating integers. -/
namespace Translate
open Finset Real PowerSieve
open scoped Classical
noncomputable section

def U (s : ℕ) := s*2^s
def Y (s : ℕ) := 1024*U s
def R (k s : ℕ) := 2^(2*k*U s)
def start (k s : ℕ) := R k s ^ 4

variable {k s : ℕ}

lemma grow (s : ℕ) : 2*U s ≤ U (s+1) := by
  unfold U
  rw [pow_succ]
  nlinarith [show 0 ≤ (2:ℕ)^s by positivity]

lemma slow {s : ℕ} (hs : 2 ≤ s) : U (s+1) ≤ 3*U s := by
  unfold U
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (2^s) hs]

lemma dominates (s : ℕ) : s ≤ U s := Nat.le_mul_of_pos_right _ (by positivity)

lemma Umono : StrictMono U := strictMono_nat_of_lt_succ (by
  intro s
  rcases s.eq_zero_or_pos with rfl|p
  · decide
  exact lt_of_lt_of_le (by have := p.trans_le (dominates s);omega) (grow s))

lemma Y_bounds (hs : 16 ≤ s) : 128 ≤ Y s ∧ Y s ≤ (2^s)^2 := by
  have small : 1024*s ≤ 2^s := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ];omega
  constructor
  · unfold Y
    have := dominates s
    omega
  rw [Y,U,← mul_assoc,pow_two]
  exact Nat.mul_le_mul_right _ small

lemma prime_list (hs : 16 ≤ s) :
    ∃ S : Finset ℕ, Primes S ∧ (∀ p ∈ S, 2^s < p ∧ p ≤ Y s) ∧ S.card = 32*2^s := by
  obtain ⟨lo,hi⟩ := Y_bounds hs
  have up : log (Y s) ≤ (2:ℝ)*s := by
    have a := log_le_log (by positivity : 0 < (Y s:ℝ)) (Nat.cast_le.mpr hi)
    push_cast at a
    rw [log_pow,log_pow] at a
    push_cast at a
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α:=ℝ) s)]
  have count : 128*2^s ≤ (Y s).primeCounting := by
    have a := (ShiftGap.Window.cheb lo).trans (mul_le_mul_of_nonneg_left up (by positivity))
    rw [show (↑(Y s):ℝ) = 1024*((s:ℝ)*2^s) by simp [Y,U]] at a
    have sp : 0 < s := by omega
    have l : (128:ℝ)*2^s ≤ (Y s).primeCounting := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (s:ℝ))
      linarith
    exact_mod_cast l
  let P := (Y s).primesLE
  let t := P \ range (2^s+1)
  have all : P ⊆ range (2^s+1) ∪ t := by
    intro p hp
    by_cases h : p ∈ range (2^s+1)
    · exact mem_union.mpr (.inl h)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hp,h⟩))
  have a := (card_le_card all).trans (card_union_le ..)
  rw [show P.card = _ from Nat.primesLE_card_eq_primeCounting _,card_range] at a
  have ne : 0 < 2^s := by positivity
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq (show 32*2^s ≤ t.card by omega)
  refine ⟨S,fun p hp => (Nat.mem_primesLE.mp (mem_sdiff.mp (sub hp)).1).2,?_,c⟩
  intro p hp
  obtain ⟨lt,out⟩ := mem_sdiff.mp (sub hp)
  rw [mem_range] at out
  exact ⟨by omega,(Nat.mem_primesLE.mp lt).1⟩

lemma R_large (hk : 2 ≤ k) (hs : 16 ≤ s) : 16 ≤ R k s := by
  have a := dominates s
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 4 ≤ 2*k*U s by nlinarith)

lemma next_small (hk : 2 ≤ k) (hs : 16 ≤ s) :
    2*start k (s+1) < (2^s)^(k*(32*2^s)) := by
  unfold start R
  rw [← pow_mul,← pow_mul,← pow_succ']
  apply Nat.pow_lt_pow_right (by decide)
  have l := Nat.mul_le_mul_left k (slow (by omega : 2 ≤ s))
  have p := Nat.mul_le_mul hk (show 1 ≤ U s by have := dominates s;omega)
  unfold U at l p ⊢
  nlinarith

def Stage (k s : ℕ) (A : Finset ℕ) := inBand k (R k s) A ∧ A.card ≤ 32*(Y s)^k ∧
  ∀ n : ℕ, 0 < n → n ≤ 2*start k (s+1) → ∃ a ∈ A, ¬ Free k (n+a)

theorem stage (hk : 2 ≤ k) (hs : 16 ≤ s) : ∃ A, Stage k s A := by
  obtain ⟨S,pr,bounds,c⟩ := prime_list hs
  have cap : ((Y s)^k)^(2^s) ≤ R k s := by
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Y_bounds hs).2 k) (2^s)).trans
    unfold R U
    simp only [← pow_mul]
    exact le_of_eq (by congr 1;ring)
  obtain ⟨A,ok,size,force⟩ := groups hk (R_large hk hs) cap 32 pr (fun p hp => (bounds p hp).2) c
  refine ⟨A,ok,size,?_⟩
  intro n pos le
  by_contra! free
  have h := Nat.le_of_dvd pos (pile pr (force n free))
  have lb : (2^s)^(k*(32*2^s)) ≤ moduli k S := by
    rw [pow_mul,← c,← prod_const]
    exact prod_le_prod₀ (by intros;exact Nat.zero_le _)
      (fun p hp => Nat.pow_le_pow_left (bounds p hp).1.le _)
  exact (next_small hk hs).not_ge (lb.trans (h.trans le))

end
end Translate

-- TranslateSparse.lean
/-! The union of the stages is admissible and has no good large translate.
Its size below X is O_k((log X)^k). -/
namespace Translate
open Finset PowerSieve
open scoped Classical
noncomputable section

variable {k : ℕ} {F : ℕ → Finset ℕ}

def Stages (k : ℕ) (F : ℕ → Finset ℕ) : Prop :=
  ∀ s, (s < 16 → F s = ∅) ∧ (16 ≤ s → Stage k s (F s))

def union (F : ℕ → Finset ℕ) : Set ℕ := {a | ∃ s, a ∈ F s}

lemma schedule (hk : 2 ≤ k) : ∃ F, Stages k F := by
  have a (s : ℕ) : ∃ A, (s < 16 → A = ∅) ∧ (16 ≤ s → Stage k s A) := by
    rcases lt_or_ge s 16 with h|h
    · exact ⟨∅,fun _ => rfl,fun hh => (h.not_ge hh).elim⟩
    obtain ⟨A,ok⟩ := stage hk h
    exact ⟨A,fun hh => (hh.not_ge h).elim,fun _ => ok⟩
  exact Classical.axiomOfChoice a

lemma band (hf : Stages k F) {a s : ℕ} (h : a ∈ F s) :
    16 ≤ s ∧ start k s ≤ a ∧ a < 2*start k s ∧ Free k a := by
  have big : 16 ≤ s := by
    by_contra! lt
    rw [(hf s).1 lt] at h
    exact notMem_empty a h
  exact ⟨big,((hf s).2 big).1 a h⟩

lemma exp_start (hk : 2 ≤ k) (s : ℕ) : 2^(U s) ≤ start k s := by
  rw [start,R,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_right (U s) hk]

lemma early (hk : 2 ≤ k) (s : ℕ) : s ≤ start k s :=
  (dominates s).trans ((Nat.lt_two_pow_self).le.trans (exp_start hk s))

theorem infinite (hk : 2 ≤ k) (hf : Stages k F) : (union F).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  let s := 16+m
  have ex := ((hf s).2 (by unfold s;omega)).2.2 1 (by decide)
    (by have := early hk (s+1);omega)
  obtain ⟨a,h,_⟩ := ex
  exact ⟨a,⟨s,h⟩,lt_of_lt_of_le (by omega : m < s)
    ((early hk s).trans (band hf h).2.1)⟩

theorem obstruction (hk : 2 ≤ k) (hf : Stages k F) : ¬Q k (union F) := by
  intro h
  obtain ⟨n,large,ok⟩ := h (2*start k 16)
  let pred := fun s => 2*start k s < n
  let s := Nat.findGreatest pred n
  have ne : 16 ≤ n := by have := early hk 16;omega
  have choice : pred 16 := large
  have lo : 16 ≤ s := Nat.le_findGreatest ne choice
  have small : 2*start k s < n := Nat.findGreatest_spec ne choice
  have ub : s+1 ≤ n := by have := early hk s;omega
  have hi : n ≤ 2*start k (s+1) :=
    le_of_not_gt (Nat.findGreatest_is_greatest (P:=pred) (by exact Nat.lt_succ_self s) ub)
  obtain ⟨a,mem,bad⟩ := ((hf s).2 lo).2.2 n (by omega) hi
  exact bad (ok a ⟨s,mem⟩ ((band hf mem).2.2.1.trans small))

lemma card_stage (hf : Stages k F) (s : ℕ) : (F s).card ≤ 32*Y s^k := by
  rcases lt_or_ge s 16 with h|h
  · simp [(hf s).1 h]
  exact ((hf s).2 h).2.1

lemma geometric (hk : 2 ≤ k) (hf : Stages k F) (s : ℕ) :
    ∑ j ∈ range (s+1), (F j).card ≤ 64*Y s^k := by
  induction s with
  | zero => simp [(hf 0).1 (by decide)]
  | succ s ih =>
    have a : 2*Y s ≤ Y (s+1) := by unfold Y;linarith [grow s]
    have big : 2*Y s^k ≤ Y (s+1)^k := by
      refine le_trans ?_ (Nat.pow_le_pow_left a k)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k by omega))
    rw [sum_range_succ]
    linarith [card_stage hf (s+1)]

theorem sparse (hk : 2 ≤ k) (hf : Stages k F) (x : ℕ) :
    Nat.count (fun a => a ∈ union F) x ≤ 64*(1024*Nat.log 2 x)^k := by
  let L := Nat.log 2 x
  let pred := fun s => U s ≤ L
  let t := Nat.findGreatest pred L
  have bound : U t ≤ L :=
    Nat.findGreatest_spec (Nat.zero_le L) (show pred 0 by simp [pred,U])
  have sub : (range x).filter (fun a => a ∈ union F) ⊆ (range (t+1)).biUnion F := by
    intro a ha
    obtain ⟨lt,s,mem⟩ := mem_filter.mp ha
    have u : U s ≤ L := Nat.le_log_of_pow_le (by decide)
      ((exp_start hk s).trans ((band hf mem).2.1.trans (mem_range.mp lt).le))
    exact mem_biUnion.mpr ⟨s,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_findGreatest (P:=pred) ((dominates s).trans u) u)),mem⟩
  rw [Nat.count_eq_card_filter_range]
  exact (card_le_card sub).trans (card_biUnion_le.trans ((geometric hk hf t).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 1024 bound) k))))

theorem negative (hk : 2 ≤ k) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ j, 0 < a j ∧ Free k (a j)) ∧
      Admissible k (Set.range a) ∧ ¬Q k (Set.range a) ∧
      ∀ j, j ≤ 64*(1024*Nat.log 2 (a j))^k := by
  obtain ⟨F,hf⟩ := schedule hk
  let p := fun a => a ∈ union F
  have inf : (Set.ofPred p).Infinite := infinite hk hf
  have eq : Set.range (Nat.nth p) = union F := Nat.range_nth_of_infinite inf
  have good (a : ℕ) (ha : a ∈ union F) : 0 < a ∧ Free k a := by
    obtain ⟨s,h⟩ := ha
    have b := band hf h
    exact ⟨lt_of_lt_of_le (by positivity : 0 < 2^(U s)) ((exp_start hk s).trans b.2.1),b.2.2.2⟩
  refine ⟨Nat.nth p,Nat.nth_strictMono inf,fun j => good _ (Nat.nth_mem_of_infinite inf j),?_,?_,?_⟩
  · rw [eq]
    exact fun q pr => ⟨0,fun a h e => (good a h).2 q pr (Nat.modEq_zero_iff_dvd.mp e)⟩
  · rw [eq];exact obstruction hk hf
  intro j
  have bd := sparse hk hf (Nat.nth p j)
  exact (Nat.count_nth_of_infinite inf j).ge.trans bd

end
end Translate

-- TranslateSieve.lean
/-! Truncated inclusion-exclusion for arbitrary forbidden residues. The
absolute error is uniform in the initial progression and the interval. -/
namespace Translate.Sieve
open Finset
open scoped Classical
noncomputable section

abbrev Filters := ℕ → Finset ℕ

def avoid (f : Filters) (k : ℕ) (P : Finset ℕ) (b N D z : ℕ) :=
  (WeightedGap.ap b N D z).filter (fun i => ∀ p ∈ P, (b+i)%p^k ∉ f p)

def localCost (f : Filters) (k p : ℕ) : ℝ := (f p).card / (p:ℝ)^k

def valid (f : Filters) (k p : ℕ) : Prop :=
  p.Prime ∧ (∀ r ∈ f p, r < p^k) ∧ localCost f k p ≤ 1/2

def V (f : Filters) (k : ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - localCost f k p)
def Z (f : Filters) (k : ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + 4*localCost f k p)
def span (f : Filters) (P : Finset ℕ) := ∑ p ∈ P, (f p).card
def base (k D : ℕ) (P : Finset ℕ) : Prop := 0 < D ∧ ∀ p ∈ P, D.Coprime (p^k)

variable {f : Filters} {k p N D b z : ℕ} {P : Finset ℕ}

lemma nn (f : Filters) (k p : ℕ) : 0 ≤ localCost f k p := by unfold localCost;positivity

lemma portion (ok : ∀ p ∈ P, valid f k p) : 0 ≤ V f k P ∧ V f k P ≤ 1 := by
  have pos (p : ℕ) (hp : p ∈ P) : 0 ≤ 1-localCost f k p :=
    sub_nonneg.mpr ((ok p hp).2.2.trans (by norm_num))
  exact ⟨prod_nonneg pos,prod_le_one₀ pos (fun p _ => sub_le_self _ (nn ..))⟩

lemma inflate (f : Filters) (k : ℕ) (P : Finset ℕ) : 1 ≤ Z f k P :=
  one_le_prod₀ (fun p _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (nn ..)))

lemma step (ok : valid f k p) (b N : ℕ) (w : ℕ → ℕ)
    (crt : ∀ r n, (n ≡ z [MOD D] ∧ n ≡ r [MOD p^k]) ↔ n ≡ w r [MOD D*p^k]) :
    ((avoid f k (insert p P) b N D z).card:ℝ) =
      (avoid f k P b N D z).card - ∑ r ∈ f p, ((avoid f k P b N (D*p^k) (w r)).card:ℝ) := by
  let S := avoid f k P b N D z
  let test := fun i => (b+i)%p^k
  have same (r : ℕ) (hr : r ∈ f p) :
      avoid f k P b N (D*p^k) (w r) = S.filter (fun i => test i = r) := by
    ext i
    simp only [S,test,avoid,WeightedGap.ap,mem_filter,← crt]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (ok.2.1 r hr)]
    tauto
  have rest : avoid f k (insert p P) b N D z = S.filter (fun i => test i ∉ f p) := by
    ext i
    simp only [S,test,avoid,mem_filter,forall_mem_insert]
    tauto
  have eq := card_filter_add_card_filter_not (s:=S) (fun i => test i ∈ f p)
  rw [rest,← Nat.cast_sum]
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add,add_comm,sum_congr rfl (fun r h => congrArg card (same r h)),
    sum_card_fiberwise_eq_card_filter]
  exact_mod_cast eq

theorem bound (b N : ℕ) (P : Finset ℕ) (ok : ∀ p ∈ P, valid f k p)
    (j D z : ℕ) (h : base k D P) :
    |((avoid f k P b N D z).card:ℝ) - (N/(D:ℝ))*V f k P| ≤
      (1+(span f P:ℝ))^j + (N/(D:ℝ))/4^j * Z f k P := by
  induction P using Finset.induction_on generalizing j D z with
  | empty =>
    have cnt := WeightedGap.apBounds b N D z h.1
    simp only [avoid,notMem_empty,false_implies,implies_true,filter_true,
      V,Z,prod_empty,span,sum_empty,Nat.cast_zero,add_zero,one_pow,mul_one]
    have h0 : 0 ≤ (N:ℝ)/D/4^j := by positivity
    rw [abs_le]
    constructor <;> linarith
  | @insert p P out ih =>
    have clean := ok p (mem_insert_self ..)
    have small (q : ℕ) (hq : q ∈ P) := ok q (mem_insert_of_mem hq)
    have old : base k D P := ⟨h.1,fun q hq => h.2 q (mem_insert_of_mem hq)⟩
    cases j with
    | zero =>
      have up : ((avoid f k (insert p P) b N D z).card:ℝ) ≤ (N:ℝ)/D+1 :=
        (Nat.cast_le.mpr (card_filter_le ..)).trans (upper_ap _ _ _ h.1)
      have mass := portion ok
      have v0 := mul_nonneg (by positivity : 0 ≤ (N:ℝ)/D) mass.1
      have v1 := mul_le_mul_of_nonneg_left mass.2 (by positivity : 0 ≤ (N:ℝ)/D)
      have z1 := mul_le_mul_of_nonneg_left (inflate f k (insert p P)) (by positivity : 0 ≤ (N:ℝ)/D)
      rw [pow_zero,pow_zero,div_one,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (avoid f k (insert p P) b N D z).card]
    | succ j =>
      have c := h.2 p (mem_insert_self ..)
      choose w hw using fun r => ap_refine (r:=r) (z:=z) c
      have next : base k (D*p^k) P := by
        refine ⟨Nat.mul_pos h.1 (Nat.pow_pos clean.1.pos),?_⟩
        intro q hq
        have ne : p ≠ q := fun e => out (e ▸ hq)
        exact (old.2 q hq).mul_left (((Nat.coprime_primes clean.1 (small q hq).1).mpr ne).pow k k)
      let u : ℕ → ℝ := fun _ => 1/(p:ℝ)^k
      let g := fun r => ((avoid f k P b N (D*p^k) (w r)).card:ℝ)
      have smaller (r : ℕ) (_ : r ∈ f p) :
          |g r - (N/(D:ℝ)*u r)*V f k P| ≤
            (1+(span f P:ℝ))^j + (N/(D:ℝ)*u r)/4^j*Z f k P := by
        have bd := ih small j _ (w r) next
        rw [Nat.cast_mul,Nat.cast_pow] at bd
        unfold u
        rw [mul_one_div,div_div]
        exact bd
      have wt : ∑ r ∈ f p, u r = localCost f k p := by
        simp only [u,sum_const,nsmul_eq_mul,localCost,mul_one_div]
      rw [step (P:=P) clean b N w hw,
        show V f k (insert p P) = _ from prod_insert (f:=fun q => 1-localCost f k q) out,
        show Z f k (insert p P) = _ from prod_insert (f:=fun q => 1+4*localCost f k q) out,
        show span f (insert p P) = _ from sum_insert (f:=fun q => (f q).card) out]
      exact WeightedGap.errorStep (ih small (j+1) _ _ old) smaller wt

end
end Translate.Sieve

-- TranslateTail.lean
/-! The loss on the medium primes is at most a constant times 2^s for
u = s 2^s and at most u^k shifts. Only elementary Chebyshev is used. -/
namespace Translate
open Finset Real Sieve
open scoped Classical
noncomputable section

lemma log_budget {P : Finset ℕ} {n : ℕ} (pr : Primes P) (cap : ∀ p ∈ P, p ≤ n) :
    ∑ p ∈ P, log (p:ℝ) ≤ 2*log 2*n := by
  have sub : P ⊆ n.primesLE := fun p h => Nat.mem_primesLE.mpr ⟨cap p h,pr p h⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => log_natCast_nonneg q)).trans
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  apply (Chebyshev.theta_le_log4_mul_x (by positivity)).trans_eq
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow];push_cast;rfl

lemma first_budget (k u : ℕ) :
    moduli k (2*u).primesLE ≤ 2^(4*k*u) := by
  have pr : Primes (2*u).primesLE := fun _ h => (Nat.mem_primesLE.mp h).2
  have h := log_budget (n:=2*u) pr (fun _ h => (Nat.mem_primesLE.mp h).1)
  have pos := modpos k pr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [moduli,Nat.cast_prod,log_prod (fun p hp => by have := (pr p hp).pos;positivity)]
  simp only [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  push_cast at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]

lemma log_band {u : ℕ} (pos : 0 < u) {P : Finset ℕ} (pr : Primes P)
    (gt : ∀ p ∈ P, u < p) (cap : ∀ p ∈ P, p ≤ 2*u) :
    ∑ p ∈ P, log (p:ℝ)/(p:ℝ)^2 ≤ 4*log 2/u := by
  calc
    _ ≤ ∑ p ∈ P, log (p:ℝ)/(u:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have := log_natCast_nonneg p
      gcongr;exact (gt p hp).le
    _ ≤ _ := by
      rw [← sum_div]
      apply (div_le_div_of_nonneg_right (log_budget pr cap) (sq_nonneg _)).trans_eq
      push_cast;field_simp;ring

lemma dyadic (j : ℕ) {u : ℕ} (pos : 0 < u) {P : Finset ℕ} (pr : Primes P)
    (gt : ∀ p ∈ P, u < p) (cap : ∀ p ∈ P, p ≤ 2^j*u) :
    ∑ p ∈ P, log (p:ℝ)/(p:ℝ)^2 ≤ 8*log 2/u := by
  induction j generalizing u P with
  | zero =>
    have e : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      (gt p hp).not_ge (by simpa using cap p hp))
    rw [e,sum_empty];positivity
  | succ j ih =>
    rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ 2*u)]
    let A := P.filter (fun p => p ≤ 2*u)
    let B := P.filter (fun p => ¬p ≤ 2*u)
    have front := log_band (P:=A) pos (fun p h => pr p (mem_filter.mp h).1)
      (fun p h => gt p (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    have back := ih (P:=B) (u:=2*u) (by positivity) (fun p h => pr p (mem_filter.mp h).1)
      (fun _ h => not_le.mp (mem_filter.mp h).2)
      (fun p h => by rw [← mul_assoc,← pow_succ];exact cap p (mem_filter.mp h).1)
    apply (add_le_add front back).trans_eq
    push_cast;ring

lemma large_tail {P : Finset ℕ} {s : ℕ} (sp : 0 < s) (pr : Primes P)
    (gt : ∀ p ∈ P, U s < p) :
    ∑ p ∈ P, ((U s:ℝ)/p)^2 ≤ 8*2^s := by
  have pos := sp.trans_le (dominates s)
  have bg : 2^s ≤ U s := Nat.le_mul_of_pos_left _ sp
  have cap (p : ℕ) (h : p ∈ P) : p ≤ 2^(∑ q ∈ P, q)*U s := by
    exact (single_le_sum (f:=id) (by intros;exact Nat.zero_le _) h).trans
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pos))
  have lg := dyadic _ pos pr gt cap
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*log 2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, (U s:ℝ)^2 * (log p/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have h : (s:ℝ)*log 2 ≤ log (p:ℝ) := by
        rw [← log_pow]
        exact log_le_log (by positivity) (by exact_mod_cast bg.trans (gt p hp).le)
      rw [div_pow,← mul_div_assoc,← mul_div_assoc,mul_comm _ ((U s:ℝ)^2)]
      gcongr
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left lg (sq_nonneg _)).trans_eq
      have l : 0 < (U s:ℝ) := by positivity
      calc
        _ = 8*log 2*(U s:ℝ) := by field_simp
        _ = _ := by simp only [U,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat];ring

lemma cost_le {k p u : ℕ} {f : Filters} (hk : 2 ≤ k) (hp : u < p)
    (len : (f p).card ≤ u^k) : localCost f k p ≤ ((u:ℝ)/p)^2 := by
  have pos : 0 < p := by omega
  calc
    _ ≤ (u:ℝ)^k / (p:ℝ)^k := div_le_div_of_nonneg_right (by exact_mod_cast len) (by positivity)
    _ ≤ _ := by
      rw [← div_pow]
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr
        (by exact_mod_cast hp.le)) hk

end
end Translate

-- TranslateBudget.lean
/-! Explicit sieve parameters. B dominates each individual absolute cost,
the small modulus, and the reciprocal of the main surviving proportion. -/
namespace Translate
open Finset Real Sieve
open scoped Classical
noncomputable section

def B (k s : ℕ) := (2:ℕ)^(512*k*U s)
def middle (k s : ℕ) := (16*(U s)^k).primesLE.filter (fun p => 2*U s < p)
def depth (s : ℕ) := 64*2^s

variable {k s : ℕ} {f : Filters}

lemma B_size (hk : 2 ≤ k) (hs : 16 ≤ s) : 32 ≤ B k s := by
  have expn := Nat.mul_le_mul hk (hs.trans (dominates s))
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ 512*k*U s by linarith)

lemma B_mod (k s : ℕ) : moduli k (2*U s).primesLE ≤ B k s :=
  (first_budget k _).trans (Nat.pow_le_pow_right (by decide) (by gcongr;norm_num))

lemma U_bound (s : ℕ) : U s ≤ 2^(2*s) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

lemma B_count (k s : ℕ) : (U s)^k ≤ B k s := by
  apply (Nat.pow_le_pow_left (U_bound s) k).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left k (dominates s)]

lemma medium_cost (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k) :
    (1+(span f (middle k s):ℝ))^(depth s) ≤ (B k s:ℝ) := by
  have sp : 0 < s := by omega
  have h : span f (middle k s) ≤ (16*(U s)^k+1)*(U s)^k := by
    have sub : middle k s ⊆ range (16*(U s)^k+1) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1)
    calc
      _ ≤ ∑ _p ∈ middle k s, (U s)^k := sum_le_sum (fun p _ => len p)
      _ = (middle k s).card*(U s)^k := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sub).trans_eq (card_range _))
  have q : 1 ≤ U s^k := Nat.pow_pos (sp.trans_le (dominates s))
  have a : 1 + span f (middle k s) ≤ (2:ℕ)^(5*k*s) := by
    calc
      _ ≤ 2^5*((U s)^k)^2 := by nlinarith
      _ ≤ 2^5*((2^(2*s))^k)^2 := by gcongr;exact U_bound s
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.mul_le_mul hk hs]
  have lim : (1 + span f (middle k s))^(depth s) ≤ B k s := by
    apply (Nat.pow_le_pow_left a _).trans
    rw [← pow_mul,B,depth,U]
    exact Nat.pow_le_pow_right (by decide) (by
      rw [show 5*k*s*(64*2^s) = 320*k*(s*2^s) by ring];gcongr;norm_num)
  exact_mod_cast lim

lemma medium_valid (hk : 2 ≤ k) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) :
    ∀ p ∈ middle k s, valid f k p := by
  intro p hp
  obtain ⟨_,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have gt := (mem_filter.mp hp).2
  have pos := pr.pos
  refine ⟨pr,ok p pr,(cost_le hk (by omega : U s < p) (len p)).trans ?_⟩
  have h : (U s:ℝ)/p ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (2:ℝ)*U s < p by exact_mod_cast gt]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

lemma medium_mass (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k) :
    ∑ p ∈ middle k s, localCost f k p ≤ 8*2^s := by
  have pr : Primes (middle k s) := fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have lo (p : ℕ) (hp : p ∈ middle k s) : U s < p := by
    have := (mem_filter.mp hp).2
    omega
  exact (sum_le_sum (fun p h => cost_le hk (lo p h) (len p))).trans
    (large_tail (by omega) pr lo)

end
end Translate

-- TranslateEstimate.lean
/-! A uniform progression estimate with a multiplicative error of 1/8
and a separate rounding term independent of the progression modulus. -/
namespace Translate.Sieve
open Finset Real
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {s k : ℕ} {f : Filters}

lemma lower_product (ok : ∀ p ∈ P, valid f k p)
    (mass : ∑ p ∈ P, localCost f k p ≤ 8*2^s) :
    1 ≤ (2:ℝ)^(32*2^s) * V f k P := by
  calc
    _ ≤ ∏ p ∈ P, exp (2*localCost f k p) * (1-localCost f k p) :=
      one_le_prod₀ (fun p hp => WeightedGap.local_main (nn ..) (ok p hp).2.2)
    _ = exp (2*∑ p ∈ P, localCost f k p) * V f k P :=
      by rw [prod_mul_distrib,V,mul_sum,exp_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (portion ok).1
      calc
        _ ≤ exp (↑(16*2^s:ℕ):ℝ) := by rw [exp_le_exp];push_cast;linarith
        _ ≤ (3:ℝ)^(16*2^s) := WeightedGap.exp_three _
        _ ≤ _ := by
          rw [show 32*2^s=2*(16*2^s) by ring,pow_mul (2:ℝ) 2]
          gcongr; norm_num

lemma upper_product (mass : ∑ p ∈ P, localCost f k p ≤ 8*2^s) :
    Z f k P ≤ (2:ℝ)^(64*2^s) := by
  calc
    _ ≤ ∏ p ∈ P, exp (4*localCost f k p) := by
      apply prod_le_prod₀ (fun p _ => by linarith [nn f k p])
      intro p _
      rw [add_comm]
      exact add_one_le_exp _
    _ = exp (4*∑ p ∈ P, localCost f k p) := by rw [mul_sum,exp_sum]
    _ ≤ exp (↑(32*2^s:ℕ):ℝ) := by rw [exp_le_exp];push_cast;linarith
    _ ≤ (3:ℝ)^(32*2^s) := WeightedGap.exp_three _
    _ ≤ _ := by
      rw [show 64*2^s=2*(32*2^s) by ring,pow_mul (2:ℝ) 2]
      gcongr;norm_num

lemma relative (ok : ∀ p ∈ P, valid f k p)
    (mass : ∑ p ∈ P, localCost f k p ≤ 8*2^s) :
    8*Z f k P ≤ (4:ℝ)^(depth s)*V f k P := by
  have h := lower_product ok mass
  calc
    _ ≤ 8*(2:ℝ)^(64*2^s) := by gcongr;exact upper_product mass
    _ ≤ 8*(2:ℝ)^(64*2^s)*(2^(32*2^s)*V f k P) := le_mul_of_one_le_right (by positivity) h
    _ = (2:ℝ)^(3+64*2^s+32*2^s)*V f k P := by rw [pow_add,pow_add];ring
    _ ≤ _ := by
      rw [show (4:ℝ)=2^2 by norm_num,depth,← pow_mul]
      apply mul_le_mul_of_nonneg_right _ (portion ok).1
      exact pow_le_pow_right₀ (by norm_num) (by
        have : 0 < 2^s := by positivity
        omega)

lemma portion_lower (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) :
    1 ≤ (B k s:ℝ) * V f k (middle k s) := by
  have valid := medium_valid hk len ok
  refine (lower_product valid (medium_mass hk hs len)).trans
    (mul_le_mul_of_nonneg_right ?_ (portion valid).1)
  have a : 32*2^s ≤ 512*k*U s := by
    have b := Nat.mul_le_mul hk hs
    rw [U,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by linarith)
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) a

lemma estimate (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k)
    (b N D z : ℕ) (coprime : base k D (middle k s)) :
    |((avoid f k (middle k s) b N D z).card:ℝ) - (N/(D:ℝ))*V f k (middle k s)| ≤
      B k s + (N/(D:ℝ))*V f k (middle k s)/8 := by
  have valid := medium_valid hk len ok
  refine (bound b N _ valid (depth s) D z coprime).trans
    (add_le_add (medium_cost hk hs len) ?_)
  have r := relative valid (medium_mass hk hs len)
  have a := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (N:ℝ)/D)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [a]

end
end Translate.Sieve

-- TranslateLarge.lean
/-! Charge the large primes after sifting the medium primes. This keeps
the same local product in the upper and lower counts. -/
namespace Translate.Sieve
open Finset Real
open scoped Classical
noncomputable section

variable {s k D : ℕ} {f : Filters}
def cutoff (k s : ℕ) := 16*(U s)^k
def largeSet (k s H : ℕ) := H.primesLE.filter (fun p => cutoff k s < p)
def volume (f : Filters) (k s N D : ℕ) := (N/(D:ℝ))*V f k (middle k s)
def struck (f : Filters) (k s b N D z q : ℕ) :=
  (avoid f k (middle k s) b N D z).filter (fun i => (b+i)%q^k ∈ f q)

lemma positive (hk : 2 ≤ k) (_hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (N D : ℕ) :
    0 ≤ volume f k s N D :=
  mul_nonneg (by positivity) (portion (medium_valid hk len ok)).1

lemma base_after {q : ℕ} (pr : q.Prime) (large : cutoff k s < q)
    (hd : base k D (middle k s)) : base k (D*q^k) (middle k s) := by
  refine ⟨Nat.mul_pos hd.1 (Nat.pow_pos pr.pos),?_⟩
  intro p hp
  obtain ⟨low,pq⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  exact (hd.2 p hp).mul_left (((Nat.coprime_primes pr pq).mpr (low.trans_lt large).ne').pow k k)

lemma strike_one (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (b N z : ℕ)
    (hd : base k D (middle k s)) {q : ℕ} (pr : q.Prime)
    (large : cutoff k s < q) (coprime : D.Coprime (q^k)) :
    ((struck f k s b N D z q).card:ℝ) ≤
      (U s:ℝ)^k * (B k s + 2 * volume f k s N D * ShiftGap.wt q) := by
  have vp := positive hk hs len ok N D
  have qp := pr.pos
  let F := fun r => (avoid f k (middle k s) b N D z).filter (fun i => b+i ≡ r [MOD q^k])
  have card := ShiftGap.coverCard (A:=struck f k s b N D z q) (S:=f q) F (by
    intro i hi
    obtain ⟨a,h⟩ := mem_filter.mp hi
    exact ⟨_,h,mem_filter.mpr ⟨a,(Nat.mod_modEq _ _).symm⟩⟩)
  have unit (r : ℕ) (_ : r ∈ f q) :
      ((F r).card:ℝ) ≤ B k s + 2 * volume f k s N D * ShiftGap.wt q := by
    obtain ⟨v,hv⟩ := ap_refine (z:=z) (r:=r) coprime
    have eq : F r = avoid f k (middle k s) b N (D*q^k) v := by
      ext i
      simp only [F,avoid,WeightedGap.ap,mem_filter,← hv]
      tauto
    rw [eq]
    have bd := (abs_le.mp (estimate hk hs len ok b N (D*q^k) v (base_after pr large hd))).2
    have identity : (N:ℝ)/↑(D*q^k)*(V f k (middle k s)) = volume f k s N D / (q:ℝ)^k := by
      rw [volume,Nat.cast_mul,Nat.cast_pow];ring
    rw [identity] at bd
    have small : volume f k s N D / (q:ℝ)^k ≤ volume f k s N D * ShiftGap.wt q := by
      rw [ShiftGap.wt,mul_one_div]
      gcongr
      exact_mod_cast qp
    linarith [show 0 ≤ volume f k s N D / (q:ℝ)^k by positivity]
  apply (card.trans (sum_le_sum unit)).trans
  rw [sum_const,nsmul_eq_mul]
  have wt : 0 ≤ ShiftGap.wt q := by unfold ShiftGap.wt;positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast len q) (by positivity)

lemma strike_all (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (b N z H : ℕ)
    (hd : base k D (middle k s)) (cp : ∀ q ∈ largeSet k s H, D.Coprime (q^k)) :
    ∑ q ∈ largeSet k s H, ((struck f k s b N D z q).card:ℝ) ≤
      (H+1:ℝ) * ((U s:ℝ)^k * B k s) + volume f k s N D / 8 := by
  have vp := positive hk hs len ok N D
  have up (q : ℕ) (hq : q ∈ largeSet k s H) :=
    strike_one hk hs len ok b N z hd (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      (mem_filter.mp hq).2 (cp q hq)
  have sub : largeSet k s H ⊆ Ioc (cutoff k s) H := fun q h =>
    mem_Ioc.mpr ⟨(mem_filter.mp h).2,(Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩
  have cnt : (largeSet k s H).card ≤ H+1 := (card_le_card sub).trans (by
    rw [Nat.card_Ioc];omega)
  have pos : 0 < U s := lt_of_lt_of_le (by omega : 0 < s) (dominates s)
  have sum := (sum_le_sum_of_subset_of_nonneg (f:=ShiftGap.wt) sub
    (by intros;unfold ShiftGap.wt;positivity)).trans (ShiftGap.tail (cutoff k s) H
      (by unfold cutoff;positivity))
  apply (sum_le_sum up).trans
  simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 2 * volume f k s N D))
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (U s)) k)).trans_eq
  rw [cutoff,Nat.cast_mul,Nat.cast_pow];push_cast;field_simp;ring

end
end Translate.Sieve

-- TranslatePass.lean
/-! A lower count for arbitrary admissible residue restrictions. -/
namespace Translate.Sieve
open Finset Real
open scoped Classical
noncomputable section

def passed (f : Filters) (k s b N D z H : ℕ) :=
  (avoid f k (middle k s) b N D z).filter
    (fun i => ∀ q ∈ largeSet k s H, (b+i)%q^k ∉ f q)

variable {s k D : ℕ} {f : Filters}

lemma volume_bound (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (N : ℕ) (dp : 0 < D)
    (small : D ≤ B k s) : (N:ℝ) ≤ (B k s:ℝ)^2 * volume f k s N D := by
  have vd := portion_lower hk hs len ok
  have vp := positive hk hs len ok N D
  calc
    _ = D*(N/(D:ℝ)) := (mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)).symm
    _ ≤ D*(N/(D:ℝ))*((B k s:ℝ)*V f k (middle k s)) := le_mul_of_one_le_right (by positivity) vd
    _ = D*(B k s:ℝ)*volume f k s N D := by unfold volume;ring
    _ ≤ _ := by rw [pow_two];gcongr

lemma pay {x n v y u : ℝ} (big : 32 ≤ x) (_up : 0 ≤ u) (cost : u ≤ x)
    (yp : 1 ≤ y) (size : x^5*y ≤ n) (vl : n ≤ x^2*v) :
    x + y*(u*x) ≤ v/4 := by
  have xp : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have a : x^3*y ≤ v := by
    apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    exact le_trans (le_of_eq (by ring : x^2*(x^3*y) = x^5*y)) (size.trans vl)
  have b : x ≤ y*(x*x) :=
    le_trans (le_mul_of_one_le_right xp.le (by linarith : 1 ≤ x))
      (le_mul_of_one_le_left (by positivity) yp)
  have c : y*(u*x) ≤ y*(x*x) := by gcongr
  have d := mul_le_mul_of_nonneg_right big (show 0 ≤ y*x^2 by positivity)
  linarith only [a,b,c,d,show 0 ≤ y*x^2 by positivity]

theorem count (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (b N z H : ℕ)
    (hd : base k D (middle k s)) (cp : ∀ q ∈ largeSet k s H, D.Coprime (q^k))
    (small : D ≤ B k s) (size : B k s ^ 5 * (H+1) ≤ N) :
    N ≤ 2 * B k s ^ 2 * (passed f k s b N D z H).card := by
  let F := avoid f k (middle k s) b N D z
  let A := passed f k s b N D z H
  let bad := struck f k s b N D z
  let Q := largeSet k s H
  have sub : F ⊆ A ∪ Q.biUnion bad := by
    intro i hi
    by_cases all : ∀ q ∈ Q, (b+i)%q^k ∉ f q
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,all⟩))
    push Not at all
    obtain ⟨q,hq,r⟩ := all
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hi,r⟩⟩))
  have c : (F.card:ℝ) ≤ A.card + ∑ q ∈ Q, ((bad q).card:ℝ) := by
    have a := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [← Nat.cast_sum,← Nat.cast_add]
    exact_mod_cast a
  let v := volume f k s N D
  have low : v - (B k s + v/8) ≤ F.card := by
    unfold v volume F
    linarith only [(abs_le.mp (estimate hk hs len ok b N D z hd)).1]
  have hi := strike_all hk hs len ok b N z H hd cp
  have bd := volume_bound hk hs len ok N hd.1 small
  have a := pay (x:=(B k s:ℝ)) (u:=(U s:ℝ)^k) (y:=(H:ℝ)+1)
    (by exact_mod_cast B_size hk hs) (by positivity) (by exact_mod_cast B_count k s)
    (by linarith [Nat.cast_nonneg (α:=ℝ) H]) (by exact_mod_cast size) bd
  have vol : v ≤ 2*(A.card:ℝ) := by
    unfold Q bad at c
    unfold v at *
    linarith only [low,c,hi,a]
  have total := bd.trans (mul_le_mul_of_nonneg_left vol (sq_nonneg _))
  rw [show 2*B k s^2*A.card = B k s^2*(2*A.card) by ring]
  exact_mod_cast total

theorem exists_one (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k) (b N z H : ℕ)
    (hd : base k D (middle k s)) (cp : ∀ q ∈ largeSet k s H, D.Coprime (q^k))
    (small : D ≤ B k s) (size : B k s ^ 5 * (H+1) ≤ N) :
    ∃ n, b ≤ n ∧ n < b+N ∧ n ≡ z [MOD D] ∧
      ∀ p : ℕ, p.Prime → 2*U s < p → p ≤ H → n%p^k ∉ f p := by
  have bd := count hk hs len ok b N z H hd cp small size
  have pos : 0 < B k s := by unfold B;positivity
  have cp := lt_of_lt_of_le ((by positivity : 0 < B k s ^ 5 * (H+1)).trans_le size) bd
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left cp)
  obtain ⟨hm,large⟩ := mem_filter.mp hi
  obtain ⟨ha,medium⟩ := mem_filter.mp hm
  obtain ⟨rng,eq⟩ := mem_filter.mp ha
  refine ⟨b+i,by omega,Nat.add_lt_add_left (mem_range.mp rng) b,eq,?_⟩
  intro p pr gt le
  rcases le_or_gt p (cutoff k s) with ml|lg
  · exact medium p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ml,pr⟩,gt⟩)
  exact large p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,lg⟩)

end
end Translate.Sieve

-- TranslateFinite.lean
/-! At most u^k admissible shifts can all be made k-free. Both signs
are included, with the supplied interval keeping all tested values positive. -/
namespace Translate
open Finset PowerSieve Sieve
open scoped Classical
noncomputable section

variable {s k : ℕ} {f : Filters} {A : Finset ℕ}

theorem residue_window (hk : 2 ≤ k) (hs : 16 ≤ s) (len : ∀ p, (f p).card ≤ (U s)^k)
    (ok : ∀ p, p.Prime → ∀ r ∈ f p, r < p^k)
    (ready : ∀ p : ℕ, p.Prime → ∃ a, a%p^k ∉ f p)
    (b N H : ℕ) (size : B k s ^ 5 * (H+1) ≤ N) :
    ∃ n, b ≤ n ∧ n < b+N ∧ ∀ p : ℕ, p.Prime → p ≤ H → n%p^k ∉ f p := by
  let S := (2*U s).primesLE
  let D := moduli k S
  have pr : Primes S := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have pick (p : ℕ) : ∃ a, p ∈ S → a%p^k ∉ f p := by
    by_cases h : p ∈ S
    · obtain ⟨a,ha⟩ := ready p (pr p h)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun ha => (h ha).elim⟩
  choose a ha using pick
  obtain ⟨z,hz⟩ := crt k pr a
  have after (q : ℕ) (pq : q.Prime) (gt : 2*U s < q) : D.Coprime (q^k) :=
    cop k pr pq (fun m => gt.not_ge (Nat.mem_primesLE.mp m).1)
  have hd : base k D (middle k s) :=
    ⟨modpos k pr,fun q h => after q (Nat.mem_primesLE.mp (mem_filter.mp h).1).2 (mem_filter.mp h).2⟩
  have cp (q : ℕ) (h : q ∈ largeSet k s H) : D.Coprime (q^k) := by
    obtain ⟨le,gt⟩ := mem_filter.mp h
    apply after q (Nat.mem_primesLE.mp le).2
    have ge : U s ≤ U s^k := by
      have pos := lt_of_lt_of_le (by omega : 0 < s) (dominates s)
      simpa using Nat.pow_le_pow_right pos (show 1 ≤ k by omega)
    unfold cutoff at gt
    omega
  obtain ⟨n,lo,hi,eq,pass⟩ := exists_one hk hs len ok b N z H hd cp (B_mod k s) size
  refine ⟨n,lo,hi,?_⟩
  intro p pp le
  rcases le_or_gt p (2*U s) with small|large
  · have h : p ∈ S := Nat.mem_primesLE.mpr ⟨small,pp⟩
    have e : n%p^k = a p%p^k := (inherit eq h).trans (hz p h)
    rw [e]
    exact ha p h
  exact pass p pp large le

def opposite (d a : ℕ) := a*(d-1)

lemma neg {d : ℕ} (dp : 0 < d) (a : ℕ) : opposite d a + a ≡ 0 [MOD d] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [opposite,← Nat.mul_succ,show (d-1).succ = d by omega,mul_comm]
  exact dvd_mul_right _ _

lemma neg_iff {d n a : ℕ} (dp : 0 < d) :
    d ∣ n+a ↔ n ≡ opposite d a [MOD d] :=
  ⟨fun h => Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr h).trans (neg dp a).symm),
    fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right a).trans (neg dp a))⟩

theorem shifts (hk : 2 ≤ k) (hs : 16 ≤ s) (len : A.card ≤ (U s)^k)
    (adm : Admissible k A) {b N X : ℕ} (pos : 0 < b)
    (size : B k s ^ 5 * (Nat.sqrt X+1) ≤ N)
    (cap : ∀ a ∈ A, b+N+a ≤ X) :
    ∃ n, b ≤ n ∧ n < b+N ∧ ∀ a ∈ A, Free k (n+a) := by
  let f : Filters := fun p => A.image (fun a => opposite (p^k) a % p^k)
  have l (p : ℕ) : (f p).card ≤ U s^k := card_image_le.trans len
  have ok (p : ℕ) (pr : p.Prime) (r : ℕ) (h : r ∈ f p) : r < p^k := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact Nat.mod_lt _ (Nat.pow_pos pr.pos)
  have rd (p : ℕ) (pr : p.Prime) : ∃ n, n%p^k ∉ f p := by
    obtain ⟨r,hr⟩ := adm p pr
    have dp : 0 < p^k := Nat.pow_pos pr.pos
    refine ⟨opposite (p^k) r,?_⟩
    intro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    have e : opposite (p^k) a ≡ opposite (p^k) r [MOD p^k] := eq
    exact hr a ha (Nat.ModEq.add_left_cancel' _ ((e.add_right a).symm.trans
      ((neg dp a).trans (neg dp r).symm)))
  obtain ⟨n,lo,hi,pass⟩ := residue_window hk hs l ok rd b N _ size
  refine ⟨n,lo,hi,?_⟩
  intro a ha p pr d
  have bound := cap a ha
  have low := prime_small hk pr (by omega) d (by omega : n+a ≤ X)
  exact pass p pr low (mem_image.mpr ⟨a,ha,((neg_iff (Nat.pow_pos pr.pos)).mp d).symm⟩)

theorem differences (hk : 2 ≤ k) (hs : 16 ≤ s) (len : A.card ≤ (U s)^k)
    (adm : Admissible k A) {b N : ℕ}
    (size : B k s ^ 5 * (Nat.sqrt (b+N)+1) ≤ N)
    (cap : ∀ a ∈ A, a < b) :
    ∃ n, b ≤ n ∧ n < b+N ∧ ∀ a ∈ A, Free k (n-a) := by
  let f : Filters := fun p => A.image (fun a => a % p^k)
  have l (p : ℕ) : (f p).card ≤ U s^k := card_image_le.trans len
  have ok (p : ℕ) (pr : p.Prime) (r : ℕ) (h : r ∈ f p) : r < p^k := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact Nat.mod_lt _ (Nat.pow_pos pr.pos)
  have rd (p : ℕ) (pr : p.Prime) : ∃ n, n%p^k ∉ f p := by
    obtain ⟨r,hr⟩ := adm p pr
    exact ⟨r,fun h => by obtain ⟨a,ha,eq⟩ := mem_image.mp h; exact hr _ ha eq⟩
  obtain ⟨n,lo,hi,pass⟩ := residue_window hk hs l ok rd b N _ size
  refine ⟨n,lo,hi,?_⟩
  intro a ha p pr d
  have lt := cap a ha
  have low := prime_small hk pr (by omega) d (by omega : n-a ≤ b+N)
  exact pass p pr low (mem_image.mpr ⟨a,ha,(Nat.modEq_iff_dvd' (by omega : a ≤ n)).mpr d⟩)

end
end Translate

-- TranslatePositive.lean
/-! Sufficient growth for property Q. All absolute constants here have
been rounded generously. The exponent of j is the point of the bound. -/
namespace Translate
open Finset PowerSieve
open scoped Classical
noncomputable section

variable {k j s X : ℕ}

def critical (k : ℕ) := 2^(8192*k*U 16)
def wide (k j X : ℕ) : Prop := (24576*k)^k*j ≤ (Nat.log 2 X)^k

lemma choose_scale (hk : 2 ≤ k) (big : critical k ≤ X) (growth : wide k j X) :
    ∃ s, 16 ≤ s ∧ j ≤ U s^k ∧ B k s ^ 16 ≤ X := by
  let L := Nat.log 2 X
  let pred := fun s => 8192*k*U s ≤ L
  have low : pred 16 := Nat.le_log_of_pow_le (by decide) big
  have short (s : ℕ) (hs : pred s) : s ≤ L :=
    (dominates s).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 8192*k)).trans hs)
  let s := Nat.findGreatest pred L
  have pick : pred s := Nat.findGreatest_spec (short 16 low) low
  have ge : 16 ≤ s := Nat.le_findGreatest (short 16 low) low
  have fail : ¬pred (s+1) := fun p =>
    Nat.findGreatest_is_greatest (P:=pred) (Nat.lt_succ_self s) (short _ p) p
  have high : L ≤ 24576*k*U s := by
    unfold pred at fail
    have a := Nat.mul_le_mul_left (8192*k) (slow (by omega : 2 ≤ s))
    linarith
  refine ⟨s,ge,?_,?_⟩
  · apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (24576*k)^k)).mp
    rw [← mul_pow]
    exact growth.trans (Nat.pow_le_pow_left high k)
  have xp : 0 < X := lt_of_lt_of_le (by unfold critical;positivity) big
  rw [B,← pow_mul,show 512*k*U s*16 = 8192*k*U s by ring]
  exact (Nat.pow_le_pow_right (by decide) pick).trans (Nat.pow_log_le_self 2 xp.ne')

lemma half (hk : 2 ≤ k) (hs : 16 ≤ s) (size : B k s^16 ≤ X) :
    B k s^5*(Nat.sqrt (2*X)+1) ≤ X/2 := by
  let M := B k s
  have mp : 32 ≤ M := B_size hk hs
  have xp : 0 < X := lt_of_lt_of_le (by unfold B;positivity) size
  have sq : (Nat.sqrt (2*X)+1)^2 ≤ 8*X := by
    have l := Nat.sqrt_le (2*X)
    have p : 1 ≤ Nat.sqrt (2*X) := Nat.le_sqrt.mpr (by omega)
    nlinarith
  have width : 32*M^10 ≤ X := by
    have p : 32 ≤ M^6 :=
      mp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 1 ≤ 6))
    exact (Nat.mul_le_mul_right (M^10) p).trans (by rw [← pow_add];exact size)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 4*M^10*(Nat.sqrt (2*X)+1)^2 := by unfold M;ring
    _ ≤ 4*M^10*(8*X) := Nat.mul_le_mul_left _ sq
    _ = 32*M^10*X := by ring
    _ ≤ X^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ width

theorem near (hk : 2 ≤ k) {A : Finset ℕ} (adm : Admissible k A)
    (bound : ∀ a ∈ A, a ≤ X) (big : critical k ≤ X) (growth : wide k A.card X) :
    ∃ n, X-X/2 ≤ n ∧ n < X ∧ ∀ a ∈ A, Free k (n+a) := by
  obtain ⟨s,hs,len,size⟩ := choose_scale hk big growth
  have xp : 0 < X := lt_of_lt_of_le (by unfold critical;positivity) big
  obtain ⟨n,l,h,p⟩ := shifts hk hs len adm (by omega : 0 < X-X/2)
    (half hk hs size) (fun a ha => by have := bound a ha;omega)
  exact ⟨n,l,by omega,p⟩

lemma admiss_prefix {a : ℕ → ℕ} (h : Admissible k (Set.range a)) (j : ℕ) :
    Admissible k ((range j).image a) := by
  intro p pr
  obtain ⟨r,hr⟩ := h p pr
  refine ⟨r,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact hr (a i) ⟨i,rfl⟩

theorem positive (hk : 2 ≤ k) {a : ℕ → ℕ} (inc : StrictMono a) (adm : Admissible k (Set.range a))
    (growth : ∀ N, ∃ j > N, wide k j (a j)) :
    Q k (Set.range a) := by
  intro N
  obtain ⟨j,large,g⟩ := growth (critical k + 2*N)
  have big : critical k + 2*N < a j := large.trans_le (inc.id_le j)
  have up (x : ℕ) (h : x ∈ (range j).image a) : x ≤ a j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (inc (mem_range.mp hi)).le
  have h : wide k ((range j).image a).card (a j) := by
    rw [card_image_of_injective _ inc.injective,card_range]
    exact g
  obtain ⟨n,l,r,ok⟩ := near hk (admiss_prefix adm j) up (by omega) h
  refine ⟨n,by omega,?_⟩
  rintro _ ⟨i,rfl⟩ small
  exact ok _ (mem_image_of_mem a (mem_range.mpr (inc.lt_iff_lt.mp (small.trans r))))

end
end Translate

-- TranslateSharp.lean
/-! Sharp order of the growth exponent. The sequence is indexed from
zero, so the mathematical position of a j is j+1. -/
namespace Translate
open Real PowerSieve
noncomputable section

lemma log_compare {x : ℕ} (xp : 0 < x) :
    (Nat.log 2 x:ℝ) ≤ 2*log x ∧ log x ≤ 2*(Nat.log 2 x:ℝ) := by
  have a := log_le_log (by positivity) (Nat.cast_le.mpr (Nat.pow_log_le_self 2 xp.ne') :
    (↑(2^Nat.log 2 x:ℕ):ℝ) ≤ x)
  have b := log_lt_log (by positivity) (Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self
    (by decide : 1 < (2:ℕ)) x) : (x:ℝ) < ↑(2^(Nat.log 2 x).succ:ℕ))
  push_cast at a b
  rw [log_pow] at a b
  push_cast at b
  rcases eq_or_lt_of_le (show 1 ≤ x from xp) with rfl|gt
  · norm_num
  have n : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) gt
  have n1 : 1 ≤ (Nat.log 2 x:ℝ) := by exact_mod_cast n
  constructor
  · linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x))]
  linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)),
    log_two_lt_d9]

def root (k j : ℕ) := ((j:ℝ)+1)^((k:ℝ)⁻¹)

lemma root_power {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : (root k j)^k = (j:ℝ)+1 :=
  rpow_inv_natCast_pow (by positivity) (by omega)

lemma root_nn (k j : ℕ) : 0 ≤ root k j := rpow_nonneg (by positivity) _

theorem fast {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ}
    (inc : StrictMono a) (adm : Admissible k (Set.range a))
    (growth : ∀ N : ℕ, ∃ j > N, exp (49152*(k:ℝ)*root k j) ≤ a j) :
    Q k (Set.range a) := by
  apply positive hk inc adm
  intro N
  obtain ⟨j,gt,lo⟩ := growth N
  have jp : 0 < a j := (Nat.zero_le N).trans_lt (gt.trans_le (inc.id_le j))
  have h := (le_log_iff_exp_le (by positivity)).mpr lo
  have e : 24576*(k:ℝ)*root k j ≤ Nat.log 2 (a j) := by
    linarith [(log_compare jp).2]
  have r := root_nn k j
  have pow := pow_le_pow_left₀ (by positivity) e k
  rw [mul_pow,root_power hk] at pow
  have result := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ (24576*(k:ℝ))^k)).trans pow
  refine ⟨j,gt,?_⟩
  unfold wide
  exact_mod_cast result

theorem slow_example {k : ℕ} (hk : 2 ≤ k) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ j, 0 < a j ∧ Free k (a j)) ∧
      Admissible k (Set.range a) ∧ ¬Q k (Set.range a) ∧
      ∀ j > 0, exp (root k j/32768) ≤ a j := by
  obtain ⟨a,inc,good,adm,no,bound⟩ := negative hk
  refine ⟨a,inc,good,adm,no,?_⟩
  intro j jp
  have p := (good j).1
  have ln := log_natCast_nonneg (a j)
  rw [← le_log_iff_exp_le (by positivity),div_le_iff₀ (by norm_num),mul_comm]
  apply (pow_le_pow_iff_left₀ (root_nn ..) (by positivity) (show k ≠ 0 by omega)).mp
  rw [root_power hk]
  calc
    _ ≤ 2*(j:ℝ) := by linarith [show 1 ≤ (j:ℝ) by exact_mod_cast jp]
    _ ≤ 2*(64*(1024*(Nat.log 2 (a j):ℝ))^k) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast bound j) (by norm_num)
    _ ≤ 2*(64*(1024*(2*log (a j)))^k) := by gcongr;exact (log_compare p).1
    _ = 128*(2048*log (a j))^k := by rw [← mul_assoc (1024:ℝ)];norm_num;ring
    _ ≤ 16^k*(2048*log (a j))^k := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (128:ℝ) ≤ 16^2) (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_assoc];norm_num

def SquareQ (a : ℕ → ℕ) :=
  ∀ N : ℕ, ∃ n > N, ∀ j, a j < n → Squarefree (n+a j)

theorem square_equiv (a : ℕ → ℕ) : SquareQ a ↔ Q 2 (Set.range a) := by
  simp only [SquareQ,Q,Set.forall_mem_range,PowerSieve.two]

theorem square_fast {a : ℕ → ℕ} (inc : StrictMono a) (adm : Admissible 2 (Set.range a))
    (growth : ∀ N : ℕ, ∃ j > N, exp (98304*√((j:ℝ)+1)) ≤ a j) : SquareQ a := by
  rw [square_equiv]
  apply fast (by decide) inc adm
  simpa only [root,sqrt_eq_rpow,one_div,Nat.cast_ofNat,show (49152:ℝ)*2 = 98304 by norm_num] using growth

theorem square_counterexample :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ j, 0 < a j ∧ Squarefree (a j)) ∧
      Admissible 2 (Set.range a) ∧ ¬SquareQ a ∧
      ∀ j : ℕ, 0 < j → exp (√((j:ℝ)+1)/32768) ≤ a j := by
  simpa only [root,sqrt_eq_rpow,one_div,Nat.cast_ofNat,square_equiv,PowerSieve.two]
    using slow_example (by decide : 2 ≤ (2:ℕ))

end
end Translate

#print axioms Translate.lift
#print axioms Translate.pack
#print axioms Translate.groups
#print axioms Translate.prime_list
#print axioms Translate.stage
#print axioms Translate.infinite
#print axioms Translate.obstruction
#print axioms Translate.sparse
#print axioms Translate.negative
#print axioms Translate.Sieve.bound
#print axioms Translate.large_tail
#print axioms Translate.medium_mass
#print axioms Translate.Sieve.estimate
#print axioms Translate.Sieve.strike_all
#print axioms Translate.Sieve.count
#print axioms Translate.residue_window
#print axioms Translate.shifts
#print axioms Translate.differences
#print axioms Translate.choose_scale
#print axioms Translate.near
#print axioms Translate.positive
#print axioms Translate.fast
#print axioms Translate.slow_example
#print axioms Translate.square_equiv
#print axioms Translate.square_fast
#print axioms Translate.square_counterexample
