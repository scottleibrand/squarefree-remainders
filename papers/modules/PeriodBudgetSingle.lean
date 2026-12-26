import PeriodBudgetReverse

/-! For one coordinate the period model is exactly the surviving
fraction for the primes through B. The odd-input convention causes
no loss since a prescribed residue modulo odd squares has an odd lift. -/
namespace PeriodBudget
open Finset ShiftGap ShiftGap.Envelope
open Representation (model primes prime_mem common_cycle)
open scoped Classical
noncomputable section
variable {a b : ℝ} {B T : ℕ}

private lemma all_hits (B n L : ℕ) :
    Representation.total L 1 (Representation.safe B n) = count (primes B) n L := by
  rw [Representation.total,Representation.tuples_sum L 0,Representation.tuples]
  simp only [sum_singleton]
  rw [Spread.flag_sum,Spread.size,count,Nat.cast_inj]
  apply congrArg Finset.card
  ext i
  rw [mem_filter,mem_range,left_mem,Representation.safe,Representation.shift_cons,
    Representation.shift_nil,Nat.add_zero]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro ok p hp
    obtain ⟨⟨pr,odd⟩,le⟩ := prime_mem.mp hp
    exact ok p pr odd le
  exact fun ok p pr odd le => ok p (prime_mem.mpr ⟨⟨pr,odd⟩,le⟩)

private lemma through (B : ℕ) : Good (primes B) := fun _ m => (prime_mem.mp m).1

lemma one_cycle (cy : Representation.cycle B T) (n : ℕ) :
    model B T 1 n = fraction (primes B) n := by
  have e := Representation.full_cycle cy (dvd_mul_right T (cycle (primes B))) 1 n
  rw [pow_one,all_hits,whole (through B),mul_comm] at e
  have pos := Nat.mul_pos cy.1 (cycle_pos (through B))
  exact mul_right_cancel₀ (by positivity : (↑(T*cycle (primes B):ℕ):ℝ) ≠ 0) e.symm

lemma covers_each (floor : periodic 1 a) {s : Finset ℕ} (hs : Good s) (x : ℕ) :
    a ≤ fraction s x := by
  let B := s.sup id
  have inc : s ⊆ primes B := fun p m => prime_mem.mpr ⟨hs p m,le_sup (f:=id) m⟩
  have cop : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right fun q hq => (coprime_two (hs q hq)).pow_right _
  obtain ⟨n,odd,eq⟩ := Nat.chineseRemainder cop 1 x
  let T := (Representation.modulus B).totient
  have cy : Representation.cycle B T := common_cycle B
  have f := floor B T n cy (Nat.odd_iff.mpr odd)
  have pos := Nat.mul_pos cy.1 (cycle_pos hs)
  apply f.trans
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos : 0 < (↑(T*cycle s:ℕ):ℝ))
  rw [← pow_one (↑(T*cycle s:ℕ):ℝ),← Representation.full_cycle cy (dvd_mul_right T (cycle s)),
    all_hits,pow_one,mul_comm (fraction s x),← whole hs]
  rw [Nat.cast_le,count,count,← same_left eq]
  exact card_le_card fun i m =>
    left_mem.mpr ⟨(left_mem.mp m).1,fun p hp => (left_mem.mp m).2 p (inc hp)⟩

theorem singleton (a : ℝ) : periodic 1 a ↔ a ≤ θ := by
  constructor
  · intro floor
    by_contra! low
    obtain ⟨s,n,hs,lt⟩ := choose low
    exact lt.not_ge (covers_each floor hs n)
  intro h B T n cy _
  rw [one_cycle cy]
  exact h.trans (lower (through B) n)

theorem first : agreement 1 := by
  intro a
  refine ⟨strict_upper le_rfl,?_⟩
  rintro ⟨b,lt,floor⟩
  rcases le_or_gt b 0 with zero|pos
  · refine ⟨0,lt.trans_le zero,1,by norm_num,Filter.Eventually.of_forall ?_⟩
    intro h P _ _ n
    unfold BudgetStatement.score
    positivity
  have tp := pos.trans_le ((singleton b).mp floor)
  have full := FullStatement.result.2.2.2.2 tp
  exact (bridge le_rfl (first_to_last full le_rfl) a).mpr ⟨b,lt,floor⟩

#print axioms singleton
#print axioms first

end
end PeriodBudget
