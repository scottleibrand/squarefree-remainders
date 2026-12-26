import PairRate

/-! Consequences for Erdős #11. These estimates count exceptional
inputs. None assert that the exceptional set is finite. -/
namespace ShiftGap.Orders
open Finset Real Rankin Branch PairBound
open scoped Classical
noncomputable section

def spike (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ q ∈ s, Allowed q ∧ W q ∧ relevant (length n) n q) ∧
    P s < n ∧ (2:ℝ)/3 < ∑ q ∈ s, 1/(ord q:ℝ)

lemma nospike {n : ℕ} (no : ¬spike n) :
    localBound allPrimes (length n) n n (3199/3200) := by
  intro s hs cheap
  have pr := fun q (hq : q ∈ s) => (hs q hq).1
  have sub : s.filter W ⊆ s := filter_subset ..
  have low : P (s.filter W) < n :=
    (prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (pr q hq).1.pos)).trans_lt cheap
  have small : ∑ q ∈ s.filter W, 1/(ord q:ℝ) ≤ 2/3 := by
    by_contra! large
    exact no ⟨s.filter W,fun q hq => ⟨pr q (sub hq),(mem_filter.mp hq).2,
      (hs q (sub hq)).2.2⟩,low,large⟩
  have extraB : ∑ q ∈ s, extra q ≤ 2/3 := by rw [sum_filter] at small; exact small
  apply (sum_le_sum (fun q hq => majorant (pr q hq))).trans
  rw [sum_add_distrib]
  exact (add_le_add (base_bound pr) extraB).trans_eq (by norm_num)

variable {ε α η : ℝ}

/-- Unconditional. Inputs with few successful tests against ordinary
prime squares, allowing the small quota η to depend on ε. -/
theorem ordinary_pair (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fun n =>
      ((passes nonW (length n) n).card:ℝ) ≤ (length n:ℝ)*η) (3/5+ε) := by
  obtain ⟨d,dp,c⟩ := margin_count he (by norm_num : (0:ℝ) < 1-3197/9600)
    (local_margin nonW _)
  exact ⟨d,dp,c.mono (fun n h => ⟨nonW_bound _ _ _,h⟩)⟩

/-- Unconditional. A local obstruction is a small-product set of active
Wieferich primes carrying more than 2/3 of reciprocal-order mass. -/
theorem except_spike (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fun n => Odd n ∧ ¬spike n ∧
      ((successes n).card:ℝ) ≤ (length n:ℝ)*η) (3/5+ε) := by
  obtain ⟨d,dp,c⟩ := margin_count he (by norm_num : (0:ℝ) < 1-3199/3200)
    (local_margin allPrimes _)
  refine ⟨d,dp,c.mono ?_⟩
  rintro n ⟨odd,no,h⟩
  exact ⟨nospike no,by rw [pass_eq odd]; exact h⟩

def fewPowers (η : ℝ) (n : ℕ) := Odd n ∧ ((successes n).card:ℝ) ≤ (length n:ℝ)*η

/-- Conditional, using the global Wieferich mass bound. -/
theorem via_orders (he : 0 < ε) (hyp : WieferichBound) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fewPowers η) (3/5+ε) := by
  obtain ⟨d,dp,c⟩ := except_spike he
  refine ⟨d,dp,c.mono ?_⟩
  rintro n ⟨odd,h⟩
  refine ⟨odd,?_,h⟩
  rintro ⟨s,hs,_,lt⟩
  exact lt.not_ge (hyp s (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩))

/-- Conditional, assuming only that a uniform positive fraction
survives every finite family of periodic obstructions. -/
theorem via_envelope (he : 0 < ε) (hyp : 0 < Envelope.θ) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fewPowers η) (3/5+ε) := by
  obtain ⟨d,dp,c⟩ := margin_count he (by positivity : 0 < Envelope.θ/2)
    (envelope_margin (by linarith))
  refine ⟨d,dp,c.mono ?_⟩
  rintro n ⟨odd,h⟩
  exact ⟨trivial,by rw [pass_eq odd];exact h⟩

lemma failure_few {n : ℕ} (ep : 0 < η) (odd : Odd n) (bad : Fails n) :
    fewPowers η n := by
  have empty : successes n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨lt,sf⟩ := success_iff.mp hi
    exact bad _ (by omega) lt sf
  exact ⟨odd,by rw [empty,card_empty,Nat.cast_zero];positivity⟩

theorem failures (he : 0 < ε) (hyp : 0 < Envelope.θ ∨ WieferichBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
      (((Icc 1 X).filter (fun n => Odd n ∧
        ∀ e : ℕ, 0 < e → 2^e < n → ¬Squarefree (n-2^e))).card:ℝ)
        ≤ C*(X:ℝ)^(3/5+ε) := by
  obtain ⟨d,dp,C,cp,bound⟩ := hyp.elim (via_envelope he) (via_orders he)
  refine ⟨C,cp,fun X xp => bound X xp _ (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2) ?_⟩
  exact fun _ h => failure_few dp (mem_filter.mp h).2.1 (mem_filter.mp h).2.2

end
end ShiftGap.Orders
