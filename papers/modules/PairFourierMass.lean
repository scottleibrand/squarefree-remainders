import PairFourierWindow
import Mathlib.Tactic.Linarith

/-! A count of equal residues controls all Fourier mass on a subgroup.
The zero frequency may be included. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

lemma residue_card (a L M : ℕ) :
    ((range L).filter (fun b => b%M = a%M)).card ≤ L/M+1 := by
  apply le_trans _ (card_range (L/M+1)).le
  apply card_le_card_of_injOn (fun b => b/M)
  · intro b hb
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hb).1).le))
  intro b hb c hc eq
  have be := (mem_filter.mp hb).2
  have ce := (mem_filter.mp hc).2
  dsimp only at eq
  simpa only [Nat.mod_add_div] using
    (congrArg₂ (· + ·) (be.trans ce.symm) (congrArg (M * ·) eq))

lemma amp_sum (de : e ∣ N) (L : ℕ) :
    ∑ c ∈ freq N e, amp L c =
      ((∑ a ∈ range L, ((range L).filter fun b => b%(N/e) = a%(N/e)).card*(freq N e).card : ℕ):ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [amp_eq]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  simp only [orth de,← sum_filter,sum_const,nsmul_eq_mul]

lemma amp_mass (de : e ∣ N) (L : ℕ) :
    ∑ c ∈ freq N e, amp L c ≤ (L:ℝ)*(L+(N:ℝ)/e) := by
  rw [amp_sum de L]
  let M := N/e
  have h (a) : ((range L).filter (fun b => b%M=a%M)).card*(freq N e).card ≤ L+M := by
    apply le_trans (Nat.mul_le_mul (residue_card a L M) (count_freq de))
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have n := sum_le_sum (s:=range L) (fun a _ => h a)
  rw [sum_const,card_range,smul_eq_mul] at n
  have ep : 0 < e := Nat.pos_of_dvd_of_pos de (NeZero.pos N)
  have me : (M:ℝ) = (N:ℝ)/e :=
    (eq_div_iff (by positivity)).mpr (by exact_mod_cast Nat.div_mul_cancel de)
  rw [← me]
  exact_mod_cast n

#print axioms amp_mass
end
end PairFourier
