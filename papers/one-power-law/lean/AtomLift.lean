import AtomUnconditional
import WindowDensity

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! On every coarse residue class the mean survives a refinement
with relative loss at most 1/D, even for a very small initial score. -/

lemma reciprocal_floor (h : ∀ p ∈ S, Allowed p) :
    1-(∑ p ∈ S, wt p) ≤ factor S := by
  unfold factor
  change _ ≤ ∏ p ∈ S, (1-wt p)
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S out ih =>
    have l := ih (fun q hq => h q (mem_insert_of_mem hq))
    have one : (1:ℝ) < p := by exact_mod_cast (h p (mem_insert_self ..)).1.one_lt
    have nn : 0 ≤ 1 - wt p := by
      rw [wt,sub_nonneg,div_le_one (by positivity)]
      exact (one_lt_pow₀ one (by decide)).le
    rw [sum_insert out,prod_insert out]
    apply le_trans _ (mul_le_mul_of_nonneg_left l nn)
    have pos (q : ℕ) : 0 ≤ wt q := by unfold wt;positivity
    linarith only [mul_nonneg (pos p) (sum_nonneg (s:=S) (fun q _ => pos q))]

lemma lift_floor (B : ℕ) (dp : 0 < D) :
    1 - 1/(D:ℝ) ≤ factor (primes B \ primes D) := by
  refine le_trans ?_ (reciprocal_floor fun p hp => (prime_mem.mp (mem_sdiff.mp hp).1).1)
  apply sub_le_sub_left
  refine le_trans ?_ (ShiftGap.tail D B dp)
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by unfold wt;positivity)
  intro p hp
  obtain ⟨inside,out⟩ := mem_sdiff.mp hp
  obtain ⟨ap,lt⟩ := prime_mem.mp inside
  exact mem_Ioc.mpr ⟨lt_of_not_ge fun l => out (prime_mem.mpr ⟨ap,l⟩),lt⟩

lemma val_range [NeZero M] (f : ℕ → ℝ) :
    ∑ n ∈ range M, f n = ∑ x : ZMod M, f x.val := by
  symm
  refine sum_bij' (fun x _ => x.val) (fun n _ => (n : ZMod M))
    (fun x _ => mem_range.mpr x.val_lt) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => ZMod.natCast_zmod_val x
  · intro n hn
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]

theorem lift_mean (le : D ≤ B) (eq : M = ∏ q ∈ primes B \ primes D, q^2) (g : ℕ → ℕ)
    (coarse : ∀ i, g i ≡ a [MOD modulus D]) (right : ∀ i, g i ≡ i [MOD M]) (T k : ℕ) :
    ∑ i ∈ range M, model B T k (g i) =
      (M:ℝ)*(factor (primes B \ primes D)*model D T k a) := by
  let S := primes B \ primes D
  have prim : ∀ p ∈ S, Nat.Prime p := fun _ hp => (prime_mem.mp (mem_sdiff.mp hp).1).1.1
  have mp : 0 < M := eq.symm ▸ (show 0 < ∏ q ∈ S, q^2 from prod_pos fun _ h => pow_pos (prim _ h).pos _)
  let _ : NeZero M := ⟨mp.ne'⟩
  rw [val_range]
  have e (w : List ℕ) :
      ∑ x : ZMod M, flag (safe B (g x.val) w) = (M:ℝ)*factor S * flag (safe D a w) := by
    rw [← rest_volume prim eq (shift w),volume,sum_mul]
    apply sum_congr rfl
    intro x _
    have h : g x.val ≡ x.val [MOD ∏ p ∈ primes B \ primes D, p^2] := by
      rw [← eq];exact right _
    rw [safe_split le _ _ _ (coarse _) h,flag_and,mul_comm]
    rfl
  simp only [model_eq,total,← sum_div]
  rw [sum_comm]
  simp_rw [e]
  rw [← mul_sum,div_eq_mul_inv,div_eq_mul_inv]
  ring

end
end LocalLaw
