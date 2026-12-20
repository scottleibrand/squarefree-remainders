import FibreThird

/-! Consequences of the direct route, independent of the estimates for the density in the infinite product model. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

theorem direct_saving (hc : c.Coprime 36) (r : reaches S δ) (dp : 0 < δ) :
    saving ↔ improves (target S c) := by
  constructor
  · rintro ⟨β,g,b⟩
    exact ⟨β,g,restrict_to b _ _⟩
  rintro ⟨β,g,b⟩
  have y : max 0 (max (1-δ) β) < 1 := max_lt zero_lt_one (max_lt (by linarith) g)
  obtain ⟨γ,f,t⟩ := exists_between y
  obtain ⟨p,e⟩ := max_lt_iff.mp f
  exact ⟨γ,t,direct hc r b p (max_lt_iff.mp e).1 (max_lt_iff.mp e).2⟩

theorem direct_exponents (hc : c.Coprime 36) (r : reaches S δ)
    (bp : 0 ≤ β) (g : 1-δ ≤ β) :
    exponent Law.Far.failure β ↔ exponent (target S c) β := by
  refine ⟨fun h γ lt => restrict_to (h γ lt) _ _,?_⟩
  intro h γ lt
  obtain ⟨η,a,b⟩ := exists_between lt
  exact direct hc r (h η a) (bp.trans_lt lt) (g.trans_lt lt) b

theorem from_primes (h : maynard) (hc : c.Coprime 36) :
    (saving ↔ improves (target Nat.Prime c)) ∧
    (∀ β : ℝ, 15/16 ≤ β → (exponent Law.Far.failure β ↔ exponent (target Nat.Prime c) β)) := by
  have r := reaches_rich (rich_prime h)
  exact ⟨direct_saving hc r (by norm_num),fun β lo => direct_exponents hc r
    (by linarith) (by linarith)⟩

theorem from_squarefree (hc : c.Coprime 36) :
    (saving ↔ improves (target Squarefree c)) ∧
    (∀ β : ℝ, 2/3 ≤ β → (exponent Law.Far.failure β ↔ exponent (target Squarefree c) β)) := by
  refine ⟨direct_saving hc reaches_square (by norm_num),?_⟩
  intro β low
  refine ⟨fun h γ lt => restrict_to (h γ lt) _ _,?_⟩
  intro h γ lt
  obtain ⟨η,g,v⟩ := exists_between lt
  obtain ⟨δ,d,p⟩ := exists_between (show max 0 (1-γ) < 1/3 from
    max_lt (by norm_num) (by linarith))
  obtain ⟨a,b⟩ := max_lt_iff.mp d
  exact direct hc (reaches_third a.le p) (h η g) (by linarith) (by linarith) v

lemma finite_power {P : ℕ → Prop} (bounded : ∃ B, ∀ n, P n → n ≤ B) : improves P := by
  obtain ⟨B,h⟩ := bounded
  refine ⟨0,zero_lt_one,B+1,by positivity,?_⟩
  intro X _ A _ mem
  have sub : A ⊆ range (B+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (h n (mem n hn)))
  have q := card_le_card sub
  rw [card_range] at q
  rw [rpow_zero,mul_one]
  exact_mod_cast q

theorem eventually_seven (h : maynard)
    (ev : ∀ᶠ n : ℕ in atTop, n.Prime → n ≡ 7 [MOD 36] →
      ∃ e : ℕ, 2^e < n ∧ Squarefree (n-2^e)) : saving := by
  apply (from_primes h (by decide : Nat.Coprime 7 36)).1.mpr
  obtain ⟨B,b⟩ := eventually_atTop.mp ev
  apply finite_power
  refine ⟨B,?_⟩
  rintro n ⟨pr,eq,_,fail⟩
  by_contra! bad
  obtain ⟨e,l,f⟩ := b n bad.le pr eq
  exact fail e l f

end
end ShiftGap.Price.Fibre
