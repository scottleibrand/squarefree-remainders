import SurviveFloor
import CoverFraction
import OrderLift

/-! Apply the finite residue inequality to a noncover by powers of two. -/
namespace ShiftGap.Envelope
open Finset Real Orders
open scoped Classical
noncomputable section

variable {q t n : ℕ} {s O : Finset ℕ}

lemma full_period (h : Allowed q) : period q ∣ q*(q-1) := by
  change ord (q^2) ∣ _
  apply ord_iff.mpr
  simpa [Nat.totient_prime_pow h.1 (by decide : 0 < 2)] using
    Nat.ModEq.pow_totient ((coprime_two h).pow_right 2)

lemma not_unit (h : Allowed q) : ¬period q ∣ 1 := by
  intro d
  have e := ord_iff.mp (divides.trans d : ord q ∣ 1)
  rw [pow_one] at e
  have := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp e.symm
  have eq := Nat.dvd_one.mp this
  exact h.1.ne_one eq

lemma label (h : Allowed q) (avoid : ¬Hit q n (1+t)) :
    ∃ a, (¬t ≡ a [MOD period q]) ∧ ∀ i, Hit q n (1+i) → i ≡ a [MOD period q] := by
  by_cases ex : ∃ a, Hit q n (1+a)
  · obtain ⟨a,hit⟩ := ex
    refine ⟨a,fun eq => avoid (((periodic h).mpr (eq.add_left 1)).trans hit),?_⟩
    intro i hi
    exact Nat.ModEq.add_left_cancel' 1 ((periodic h).mp
      (Nat.ModEq.trans hi (Nat.ModEq.symm hit)))
  refine ⟨t+1,?_,fun i hi => (ex ⟨i,hi⟩).elim⟩
  intro eq
  have d := (Nat.modEq_iff_dvd' (by omega : t ≤ t+1)).mp eq
  rw [Nat.add_sub_cancel_left] at d
  exact not_unit h d

/-- Keep the cheap 1−1/q factor at any desired subset of ordinary primes. -/
theorem survivor (hs : Good s) (sub : O ⊆ s) (ord : ∀ q ∈ O, ¬W q)
    (nc : ¬ Covers s n) :
    (∏ q ∈ O, ((q-1:ℕ):ℝ)/q) / 2^(s\O).card ≤ fraction s n := by
  obtain ⟨t,_,clear⟩ := escape 1 hs nc
  have ex : ∀ q ∈ s, ∃ a, (¬t ≡ a [MOD period q]) ∧
      ∀ i, Hit q n (1+i) → i ≡ a [MOD period q] :=
    fun q hq => label (hs q hq) (fun hit => clear ⟨q,hq,hit⟩)
  choose! a skip all using ex
  have ox : ResidueFloor.designated O period := by
    intro q hq
    have h := hs q (sub hq)
    exact ⟨h.1,(dvd_mul_right q (Orders.ord q)).trans (ordinary h (ord q hq)),full_period h⟩
  have incl : ResidueFloor.free (cycle s) period a s ⊆ left s n (cycle s) := by
    intro i hi
    obtain ⟨l,avo⟩ := mem_filter.mp hi
    exact left_mem.mpr ⟨mem_range.mp l,fun q hq hit => avo q hq (all q hq i hit)⟩
  have floor := ResidueFloor.product_bound (cycle_pos hs)
    (fun q hq => dvd_prod_of_mem period hq) sub ox (show ResidueFloor.safe period a s t from skip)
  rw [fraction,le_div_iff₀ (by exact_mod_cast cycle_pos hs : 0 < (cycle s:ℝ)),mul_comm]
  exact floor.trans (by exact_mod_cast (show (ResidueFloor.free (cycle s) period a s).card ≤
    count s n (cycle s) from card_le_card incl))

end
end ShiftGap.Envelope
