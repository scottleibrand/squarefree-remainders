import TowellLabels

/-! Independent draws. The parity coordinate retains exactly half the
mass for every choice of the odd-prime labels. -/
namespace TowellComparison
open TowellStatement Finset PairBound.Law PairBound.Correlation Filter
open scoped Classical
noncomputable section

variable {P H U : Finset ℕ} {b N p q h t n X : ℕ} {F : Score} {S : Record}

lemma model_empty (H : Finset ℕ) (F : Score) : model ∅ H F = F ∅ := by
  rw [model,dite_eq_right (by simp)]

lemma model_step (top : ∀ q ∈ P, q < p) (H : Finset ℕ) (F : Score) :
    model (insert p P) H F =
    (∑ t ∈ range (p^2), model P H (fun s => F (s ∪ row H p t))) / (p:ℝ)^2 := by
  have h := insert_nonempty p P
  have e : (insert p P).max' h = p := by
    apply le_antisymm _ (le_max' _ _ (mem_insert_self ..))
    obtain eq|u := mem_insert.mp (max'_mem _ h)
    · exact eq.le
    exact (top _ u).le
  rw [model,dite_eq_left h]
  simp only [e,erase_insert (show p ∉ P from fun u => (top p u).false)]

lemma model_bound (pr : Primes P) (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) :
    |model P H F| ≤ 1 := by
  induction P using induction_on_max generalizing F with
  | empty => rw [model_empty];exact ok _
  | insert p P top ih =>
    have pos := (pr p (mem_insert_self ..)).pos
    have sub := pr.sub (subset_insert p P)
    rw [model_step top,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^2)]
    apply (div_le_one (by positivity)).mpr
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _ ∈ range (p^2), (1:ℝ))
    · exact sum_le_sum (fun t _ => ih sub (fun s => ok (s ∪ row H p t)))
    simp

lemma parity_draw (odd : 2 ∉ U) (H : Finset ℕ) (F : Score) (lt : t < 4) :
    test U H F (Far.draw (mask 1 (probes H)) 2 t ∅) =
    if t ≠ 0 ∧ t ≠ 2 then F ∅ else 0 := by
  have empty : decode U H (Far.draw (mask 1 (probes H)) 2 t ∅) = ∅ := by
    ext ⟨q,h⟩
    by_cases e : q = 2
    · simp [decode,e,odd]
    unfold Far.draw
    split <;> simp [decode,e]
  have probe (j : ℕ) (hj : j ∈ probes H) (small : j < 4) :
      (2,j) ∈ Far.draw (mask 1 (probes H)) 2 t ∅ ↔ t = j := by
    have w := Far.mark (q:=2) (p:=2) (t:=t) (W:=∅) hj lt
    rw [show (2:ℕ)^2=4 by decide, Nat.mod_eq_of_lt small, Nat.ModEq,
        Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt lt] at w
    simpa [eq_comm] using w
  simp only [test,empty,probe 0 (by simp [probes]) (by decide),
    probe 2 (by simp [probes]) (by decide)]

lemma parity_base (odd : 2 ∉ U) (H : Finset ℕ) (F : Score) :
    ideal 2 (mask 1 (probes H)) {2} (test U H F) = F ∅ / 2 := by
  have v := mask_valid 1 (probes H) (show Primes {2} by simp [Primes,Nat.prime_two])
  rw [show ({2} : Finset ℕ) = insert 2 ∅ from rfl,
    Far.full (P:=∅) Nat.prime_two (v.2 _ (mem_singleton_self ..)) (by simp),
    show (2:ℕ)^2=4 by decide]
  have eq (t : ℕ) (l : t ∈ range 4) :
      ideal 2 (mask 1 (probes H)) ∅ (fun s => test U H F (Far.draw (mask 1 (probes H)) 2 t s)) =
        if t ≠ 0 ∧ t ≠ 2 then F ∅ else 0 := by
    rw [ideal_zero]
    exact parity_draw odd H F (mem_range.mp l)
  rw [sum_congr rfl eq]
  norm_num [sum_range_succ]
  ring

lemma parity_model (odd : 2 ∉ U) (sub : P ⊆ U) (pr : Primes P) (H : Finset ℕ) (F : Score) :
    ideal 2 (mask 1 (probes H)) (insert 2 P) (test U H F) = model P H F / 2 := by
  induction P using induction_on_max generalizing F with
  | empty => rw [model_empty];exact parity_base odd H F
  | insert p P top ih =>
    have pp := pr p (mem_insert_self ..)
    have mem := sub (mem_insert_self ..)
    have gt : 2 < p := lt_of_le_of_ne pp.two_le (fun e => odd (e.symm ▸ mem))
    have prev := pr.sub (subset_insert p P)
    have prev' := (subset_insert p P).trans sub
    have up (q) (hq : q ∈ insert 2 P) : q < p := by
      rcases mem_insert.mp hq with rfl|h
      · exact gt
      exact top q h
    have valid := (mask_valid 1 (probes H) pr).2 p (mem_insert_self ..)
    rw [insert_comm,Far.full pp valid up,model_step top]
    have eq (t : ℕ) (ht : t ∈ range (p^2)) :
        ideal 2 (mask 1 (probes H)) (insert 2 P)
          (fun s => test U H F (Far.draw (mask 1 (probes H)) p t s)) =
        model P H (fun s => F (s ∪ row H p t)) / 2 := by
      rw [draw_step mem gt (mem_range.mp ht)]
      exact ih prev' prev _
    rw [sum_congr rfl eq,← sum_div,div_right_comm]

end
end TowellComparison
