import EarlyLimit

/-! Upper bound from the minimum number R of required distinct prime
witnesses in a length-L run. The R tests are selected by the current
residues, so there is no loss for choosing them. -/
namespace ShiftGap.Early
open Finset Real Filter Branch
open scoped Classical Topology
noncomputable section

def required (L R : ℕ) := ∀ n, Need R 1 L n

lemma force_R {L R : ℕ}
    (min : ∀ s : Finset ℕ, Envelope.Good s → ∀ n, (∀ i < L, Blocks s n (1+i)) → R ≤ s.card) :
    required L R := by
  intro n s hs small
  by_contra! all
  exact not_le_of_gt small (min s hs n all)

theorem need_count {γ : ℝ} (lt : γ < Envelope.θ) :
    ∀ᶠ L : ℕ in atTop, ∀ R : ℕ, (R:ℝ) ≤ L*γ → required L R := by
  filter_upwards [Envelope.witness_count lt] with L h
  intro R le
  apply force_R
  intro s hs n block
  exact Nat.cast_le.mp (le.trans (h s hs n block))

def price (R : ℕ) := 2 * (2 * exp 2 / (R:ℝ))^R

theorem sample_upper {s : Finset ℕ} (hs : Envelope.Good s) {L R : ℕ}
    (req : required L R) (rp : 0 < R) :
    exactRate L s ≤ price R := by
  let B := ∑ q ∈ s, q
  have max (q : ℕ) (hq : q ∈ s) : q ≤ B :=
    single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
  apply le_of_tendsto (tendsto_period (thru_period L s) (D_pos hs))
  filter_upwards [eventually_ge_atTop ((B^2)^R),eventually_gt_atTop 0] with X size pos
  let A := (Ioc 0 X).filter (thru L s)
  have small (n : ℕ) (hn : n ∈ A) : SmallFailures 1 L B n := by
    intro i hi
    obtain ⟨q,hq,hit⟩ := (mem_filter.mp hn).2.2 i hi
    exact ⟨q,max q hq,hs q hq,hit⟩
  have upper := guidedTree rp R ∅ A (by simp) (by simp)
    (X:=X) (B:=B) (by simpa [modulus] using size) (by simp [Pattern])
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2) (fun n _ => req n) small
  simp only [modulus,prod_empty,Nat.cast_one,div_one] at upper
  have eq : exp (R:ℝ)^2 = exp 2 ^ R := by
    rw [← exp_nat_mul,← exp_nat_mul];push_cast;ring_nf
  change A.card/(X:ℝ) ≤ _
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*X*budget R ∅*(2/(R:ℝ))^R := upper
    _ ≤ 2*X*exp R^2*(2/(R:ℝ))^R := by gcongr;exact initial_budget R
    _ = _ := by rw [eq,price,div_pow,div_pow,mul_pow];ring

theorem upper {L R : ℕ} (req : required L R) (rp : 0 < R) : α L ≤ price R := by
  apply csSup_le (some_rate L)
  rintro _ ⟨s,hs,rfl⟩
  exact sample_upper hs req rp

end
end ShiftGap.Early
