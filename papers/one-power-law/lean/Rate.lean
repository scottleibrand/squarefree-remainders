import ExceptionBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-! An explicit iterated-logarithm estimate and an eventual bound beating every
fixed power of a logarithm, outside the periodic obstruction. -/
namespace ShiftGap
open Finset Filter
noncomputable section

/-- No legal positive exponent works. -/
def Fails (n : ℕ) : Prop := ∀ e : ℕ, 0 < e → 2^e < n → ¬Squarefree (n-2^e)

/-- A local obstruction forbids every exponent, including exponent zero. -/
def Obstruction (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ q ∈ s, Allowed q) ∧ Covers s n

def Residual (n : ℕ) : Prop := Odd n ∧ Fails n ∧ ¬Obstruction n

open scoped Classical in
def residualThrough (X : ℕ) := (Icc 1 X).filter Residual

def depth (X : ℕ) := Nat.log 2 (Nat.log 2 X)

theorem cubic {r : ℕ} (hr : 16 ≤ r) : 4 * r^3 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    have b : 4 * (r+1)^3 ≤ 4 * r^3 * 2 := by
      have l : 4*(r+1) ≤ 5*r := by omega
      have h := Nat.pow_le_pow_left l 3
      nlinarith
    exact b.trans (Nat.mul_le_mul_right 2 ih)

theorem parameters {X r : ℕ} (hr : 16 ≤ r) (hX : 2^(2^r) ≤ X) :
    let B : ℕ := 2^(2*r^2)
    let L : ℕ := 2^(r-1)
    (B^2)^r ≤ X ∧ 2^L * r^r ≤ X ∧ L * r^r ≤ B := by
  dsimp only
  have h1 := cubic hr
  have h2 : r^r ≤ 2^(r^2) := by
    rw [pow_two, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le _
  have hd : 2^r = (2:ℕ)^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have le : r^2 ≤ r^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hX
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    convert h1 using 1
    ring
  · apply le_trans _ hX
    apply le_trans (Nat.mul_le_mul_left _ h2)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_trans (Nat.mul_le_mul_left _ h2)
    rw [← pow_add]
    have : r ≤ r^2 := Nat.le_self_pow (by decide) _
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A finite inequality. It applies whenever 2^(2^r) ≤ X, even if a finite
cover exists elsewhere. The set A can be any subset of the residual failures. -/
theorem explicitRate {A : Finset ℕ} {X r : ℕ} (hr : 16 ≤ r) (hX : 2^(2^r) ≤ X)
    (hx : ∀ n ∈ A, n ≤ X) (ha : ∀ n ∈ A, Residual n) :
    (A.card:ℝ) * (r:ℝ)^r ≤ X * 4 * (2 * Real.exp 2)^r := by
  classical
  let B : ℕ := 2^(2*r^2)
  let L : ℕ := 2^(r-1)
  let S := A.filter (fun n => 2^L < n)
  let T := A.filter (fun n => ¬2^L < n)
  obtain ⟨size,sm,sl⟩ := parameters hr hX
  have hB : 0 < B := by unfold B; positivity
  have hr' : 0 < r := by omega
  have sub : S ⊆ A := filter_subset ..
  have bad : ∀ n ∈ S, BadBlock 1 L n := by
    intro n hn i hi
    have c := (mem_filter.mp hn).2
    have p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 1+i ≤ L by omega)) c
    exact ⟨p,(ha n (sub hn)).2.1 _ (by omega) p⟩
  have nc : ∀ n ∈ S, NoSmallCover r n := fun n hn s hs _ co =>
    (ha n (sub hn)).2.2 ⟨s,hs,co⟩
  have bound := exceptionBound (b:=1) (by decide) hB hr' (le_refl L) size
    (fun n hn => hx n (sub hn)) (fun n hn => (ha n (sub hn)).1) bad nc
  have ht : T ⊆ Ioc 0 (2^L) := by
    intro n hn
    obtain ⟨ha',le⟩ := mem_filter.mp hn
    have odd := (ha n ha').1
    exact mem_Ioc.mpr ⟨by obtain ⟨k,hk⟩ := odd; omega,by omega⟩
  have ht' : T.card ≤ 2^L := by simpa using card_le_card ht
  have part : A.card = S.card + T.card := (card_filter_add_card_filter_not ..).symm
  have tt : (T.card:ℝ) * (r:ℝ)^r ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_right (r^r) ht').trans sm
  have hb' : 0 < (B:ℝ) := by positivity
  have st : ((L:ℝ)/B) * (r:ℝ)^r ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb',one_mul]
    exact_mod_cast sl
  have hs : (S.card:ℝ) * (r:ℝ)^r ≤ X * (1 + 2 * (2 * Real.exp 2)^r) := by
    apply le_trans (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ (r:ℝ)^r))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul,mul_assoc,← mul_pow,div_mul_cancel₀ _ (by positivity)]
    gcongr
  have big : (1:ℝ) ≤ (2*Real.exp 2)^r := one_le_pow₀ (by
    have h := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)
    linarith)
  rw [part,Nat.cast_add,add_mul]
  linarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) X)]


theorem logComparison (a r X : ℕ) (hr : 16 ≤ r) (hl : Nat.log 2 X < 2^(r+1))
    (ht : 4 * (2 * Real.exp 2) * 2^(2*a) ≤ (r:ℝ)) :
    4 * (2 * Real.exp 2)^r * (Nat.log 2 X : ℝ)^a ≤ (r:ℝ)^r := by
  have h1 : (Nat.log 2 X : ℝ)^a ≤ ((2:ℝ)^(2*a))^r := by
    rw [← pow_mul, show 2*a*r = 2*r*a by ring, pow_mul]
    have hx : Nat.log 2 X ≤ 2^(2*r) :=
      hl.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) _
  have h4 : (4:ℝ) ≤ 4^r := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ r by omega))
  calc
    _ ≤ (4:ℝ)^r * (2 * Real.exp 2)^r * ((2:ℝ)^(2*a))^r := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht _

theorem invLog (a : ℕ) : ∀ᶠ X : ℕ in atTop,
    (residualThrough X).card * (Nat.log 2 X)^a ≤ X := by
  classical
  obtain ⟨t,ht⟩ := exists_nat_gt (4 * (2 * Real.exp 2) * 2^(2*a))
  filter_upwards [eventually_ge_atTop (2^(2^(16+t)) : ℕ)] with X hX
  let r := depth X
  have h0 : 16+t ≤ r := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) hX)
  have hr : 16 ≤ r := by omega
  have hx : 2^(2^r) ≤ X := by
    have p : 0 < X := lt_of_lt_of_le (by positivity) hX
    have hs : 0 < Nat.log 2 X := lt_of_lt_of_le (by positivity)
      (Nat.le_log_of_pow_le (by decide) hX)
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.pow_log_le_self 2 hs.ne')).trans
      (Nat.pow_log_le_self 2 p.ne')
  have cmp := logComparison a r X hr (Nat.lt_pow_succ_log_self (by decide) _)
    (ht.le.trans (by exact_mod_cast (show t ≤ r by omega)))
  have bound := explicitRate (A:=residualThrough X) hr hx
    (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) (fun n hn => (mem_filter.mp hn).2)
  suffices ((residualThrough X).card : ℝ) * (Nat.log 2 X : ℝ)^a ≤ X by exact_mod_cast this
  have pos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  apply le_of_mul_le_mul_right _ (pow_pos pos r)
  calc
    _ = ((residualThrough X).card : ℝ) * (r:ℝ)^r * (Nat.log 2 X : ℝ)^a := by ring
    _ ≤ (X:ℝ) * 4 * (2 * Real.exp 2)^r * (Nat.log 2 X : ℝ)^a :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ ≤ _ := by rw [mul_assoc (X:ℝ),mul_assoc (X:ℝ)]; gcongr

end
end ShiftGap
