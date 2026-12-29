import Rigidity.MarginalState

namespace Rigidity
open Real Finset
noncomputable section

variable {s : TrieState} {w : ℕ} {ps : List ℕ}

/-- A zero vacancy kills every payment above the vertex. -/
theorem merge_occupied (h : ∀ q, vacancy s (q/2) ≤ vacancy s q)
    (pay : ℕ → ℕ → ℕ) (hw : vacancy s w = 0) : mergeSum (vacancy s) pay w ps = 0 := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [mergeSum,ih (Nat.eq_zero_of_le_zero ((h w).trans hw.le))]
    simp [clearPart,hw]

/-- Every path has at most one stop. The zero sentinel includes the root. -/
theorem stop_unique (h : ∀ q, vacancy s (q/2) ≤ vacancy s q) (w : ℕ) (ps : List ℕ) :
    (∀ pay, mergeSum (vacancy s) pay w ps = 0) ∨
      ∃ u, ∃ p ∈ ps, ∀ pay, mergeSum (vacancy s) pay w ps = pay u p := by
  induction ps generalizing w with
  | nil => exact Or.inl (fun _ => rfl)
  | cons p ps ih =>
    by_cases he : vacancy s (w/2) = vacancy s w
    · simpa only [mergeSum,clearPart,he,tsub_self,zero_mul,zero_add] using
        ((ih (w/2)).imp_right (fun ⟨u,v,hv,h'⟩ => ⟨u,v,List.mem_cons_of_mem p hv,h'⟩))
    have hh := h w
    have h1 := vacancy_le s w
    have hl : vacancy s w = 1 := by omega
    have hu : vacancy s (w/2) = 0 := by omega
    right
    refine ⟨w,p,List.mem_cons_self,fun pay => ?_⟩
    rw [mergeSum,merge_occupied h pay hu]
    simp [clearPart,hl,hu]

theorem ancestor_payment (h : ∀ q, vacancy s (q/2) ≤ vacancy s q)
    {q : ℕ} (hq : 0 < q) (hw : w < 32) (hu : treeBelow q w = true) (ps : List ℕ) :
    mergeSum (vacancy s) (fun u p => if treeBelow u q then p else 0) w ps =
      vacancy s q * stopPay s w ps := by
  unfold stopPay
  induction ps generalizing w with
  | nil => simp [mergeSum]
  | cons p ps ih =>
    have hl : q ≤ w := by
      simp only [treeBelow,Bool.or_eq_true,beq_iff_eq] at hu
      omega
    by_cases he : q = w
    · subst w
      by_cases hh : vacancy s q = 0
      · rw [merge_occupied h _ hh,hh,zero_mul]
      have hv : vacancy s q = 1 := by have := vacancy_le s q; omega
      rw [hv,one_mul]
      suffices ∀ (l : List ℕ) (u : ℕ), treeBelow u q = true → 0 < u →
          mergeSum (vacancy s) (fun a p => if treeBelow a q then p else 0) u l =
            mergeSum (vacancy s) (fun _ p => p) u l by
        exact this _ _ (by simp [treeBelow]) hq
      intro l
      induction l with
      | nil => intros; rfl
      | cons x xs hi =>
        intro u hq' hu'
        rw [mergeSum,mergeSum,ite_eq_left hq']
        by_cases hz : u/2 = 0
        · have hs : vacancy s (u/2) = 0 := by simp [hz,vacancy]
          rw [merge_occupied h _ hs, merge_occupied h _ hs]
        · rw [hi _ _ (by omega)]
          simp only [treeBelow,Bool.or_eq_true,beq_iff_eq] at hq' ⊢
          omega
    have hn : treeBelow w q = false := by
      simp [treeBelow]; omega
    have hup : treeBelow q (w/2) = true := by
      simp only [treeBelow,Bool.or_eq_true,beq_iff_eq] at hu ⊢
      omega
    have hb : vacancy s q ≤ vacancy s (w/2) := by
      have h1 := h (w/2)
      have h2 := h (w/4)
      have h3 := h (w/8)
      simp only [treeBelow,Bool.or_eq_true,beq_iff_eq] at hu
      rcases hu with (((ha|ha)|ha)|ha)|ha <;> subst q <;> simp only [Nat.div_div_eq_div_mul] at * <;>
        norm_num at * <;> omega
    rw [mergeSum,mergeSum,ih (by omega) hup]
    have hz : vacancy s q * clearPart (vacancy s) w = 0 := by
      have hj := vacancy_le s w
      unfold clearPart
      by_cases hy : vacancy s q = 0
      · simp [hy]
      · rw [show vacancy s w - vacancy s (w/2) = 0 by omega,mul_zero]
    simp [hn,mul_add,← mul_assoc,hz]


private theorem entropy_at_zero : 0 ≤ stepCredit (.bothFree 0) := by
  simp only [stepCredit,neg_zero,zero_mul,sub_zero,one_mul,zero_sub]
  exact neg_nonneg.mpr (log_nonpos (by norm_num) (by norm_num))

theorem trie_pay_bounds (h : ∀ q, vacancy s (q/2) ≤ vacancy s q) (w : ℕ)
    (hp : ∀ p ∈ ps, p < treeDen) :
    pairChance (stopPay s w ps) = (stopPay s w ps:ℝ) / treeDen ∧
    (mergeSum (vacancy s) (fun _ p => triLower p) w ps : ℝ) / entropyUnits ≤
      stepCredit (.bothFree (pairChance (stopPay s w ps))) := by
  have ht : (0:ℝ) < treeDen := by norm_num [treeDen]
  unfold stopPay
  rcases stop_unique h w ps with h0|⟨u,p,hm,he⟩
  · simp only [h0,pairChance,Nat.cast_zero,zero_div,min_eq_right zero_le_one]
    exact ⟨trivial,entropy_at_zero⟩
  have hu := hp p hm
  have h' : (p:ℝ)/treeDen ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hu.le)
  simp only [he,pairChance,min_eq_right h']
  refine ⟨trivial,?_⟩
  by_cases h0 : p = 0
  · subst p
    simpa [triLower] using entropy_at_zero
  exact triLower_sound (Nat.pos_of_ne_zero h0) hu

theorem trie_prob (h : ∀ q, vacancy s (q/2) ≤ vacancy s q)
    (_hw : 0 < w) (he : vacancy s w = vacancy s (2*w)*vacancy s (2*w+1))
    (hp : ∀ p ∈ ps, p < treeDen) :
    nextFreeProb (childStep (trieChoice s w ps)) = (stopPay s w ps:ℝ) / treeDen := by
  have hm : vacancy s w = 0 → stopPay s w ps = 0 := merge_occupied h _
  unfold trieChoice
  split <;> rename_i h1 h2
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    simp [nextFreeProb,childStep,hm hx]
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    simp [nextFreeProb,childStep,hm hx]
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    simp [nextFreeProb,childStep,hm hx]
  · exact (trie_pay_bounds h w hp).1

theorem trie_credit (h : ∀ q, vacancy s (q/2) ≤ vacancy s q)
    (hw : 0 < w) (he : vacancy s w = vacancy s (2*w)*vacancy s (2*w+1))
    (hp : ∀ p ∈ ps, p < treeDen) :
    (rowCredit (vacancy s) w ps:ℝ) / entropyUnits ≤ stepCredit (childStep (trieChoice s w ps)) := by
  have hm : vacancy s w = 0 →
    mergeSum (vacancy s) (fun _ p => triLower p) w ps = 0 := merge_occupied h _
  have hl : 0 < 2*w := by omega
  have ht : 0 < 2*w+1 := by omega
  unfold trieChoice rowCredit
  rw [he]
  split <;> rename_i h1 h2
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    rw [hm hx]
    simp [vacancy,h1,h2,childStep,stepCredit]
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    rw [hm hx]
    simpa [vacancy,h1,h2,hl,childStep,stepCredit] using fairBit_lower
  · have hx : vacancy s w = 0 := he.trans (by simp [vacancy,h1,h2])
    rw [hm hx]
    simpa [vacancy,h1,h2,ht,childStep,stepCredit] using fairBit_lower
  · simpa [vacancy,h1,h2,hl,ht,childStep] using (trie_pay_bounds h w hp).2

end
end Rigidity
