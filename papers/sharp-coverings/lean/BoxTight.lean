import BoxAnswer

namespace Protected
open Real Finset
noncomputable section

def Tight (F : Finset ℕ) (a : ℕ → ℕ) (L : ℕ) :=
  ∀ x M, Explain F id a x M → M.card ≤ F.card → F.card ≤ (atPrime M 2).card + L

lemma bill_split (b : ℝ) (M : Finset Mark) :
    bill b M = M.card * b + (atPrime M 2).card * (log 2 - b) := by
  have eq (m : Mark) : price b m.1 = b + (if m.1 = 2 then log 2 - b else 0) := by
    unfold price
    split <;> ring
  simp only [bill,eq,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,atPrime]

/-- For a fixed fraction of the extremal rate the possible shortfall in
the number of binary witnesses is bounded independently of the rank. -/
theorem near {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, ∀ (F G : Finset ℕ) (a : ℕ → ℕ), Finish F id a G a →
      (∀ q ∈ G, 1 < q ∧ c * 2^F.card ≤ (q:ℝ)) → Tight F a L := by
  obtain ⟨b,hb,strict⟩ := available
  obtain ⟨X,_,H⟩ := price_floor hb
  obtain ⟨L,hL⟩ := exists_nat_gt ((X-log c)/(log 2-b))
  have pos := sub_pos.mpr strict
  refine ⟨L,fun F G a cover big x M e sm => ?_⟩
  obtain ⟨q,hq,z⟩ := H F id a G a x M e cover (fun q h => (big q h).1)
  have low := log_le_log (show 0 < c * 2^F.card by positivity) (big q hq).2
  rw [log_mul hc.ne' (by positivity),log_pow] at low
  rw [bill_split] at z
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) hb.pos.le
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_right _ pos
  linarith only [low,z,le,(div_lt_iff₀ pos).mp hL]

lemma tight_at {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, ∀ (S : Finset ℕ) (a : ℕ → ℕ), Minimal S a → ∀ m ∈ S,
      c*2^(S.filter (· < m)).card ≤ (m:ℝ) → Tight (S.filter (· < m)) a L := by
  obtain ⟨L,h⟩ := near hc
  refine ⟨L,fun S a g m _ large => ?_⟩
  let F := S.filter (· < m)
  apply h F (S \ F)
  · intro x hx
    obtain ⟨q,hq,hit⟩ := g.2.1 x
    exact ⟨q,mem_sdiff.mpr ⟨hq,fun e => hx q e hit⟩,hit⟩
  intro q hq
  obtain ⟨u,v⟩ := mem_sdiff.mp hq
  have le : m ≤ q := le_of_not_gt fun lt => v (mem_filter.mpr ⟨u,lt⟩)
  exact ⟨g.1 q u, large.trans (Nat.cast_le.mpr le)⟩

#print axioms tight_at
end
end Protected
