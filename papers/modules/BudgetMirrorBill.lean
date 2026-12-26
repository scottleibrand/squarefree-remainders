import BudgetMirrorGroup

/-! Each group in the terminal partition pays at most the same absolute
error. The incidence bound charges only groups with legal choices. -/
namespace Budget.Mirror
open Finset BinaryLayer BudgetStatement Spread Terminal TerminalStatement
open EdgeLaw (live group group_size costs)
open scoped Classical
noncomputable section
variable {P s : Finset ℕ} {h k L r n t : ℕ} {b δ : ℝ}

def separated (h n t : ℕ) :=
  ∀ s ∈ layer h (h-1), value s < n ∨ 2^(t+1) ≤ value s - n

def scale (r : ℕ) : ℝ := (2:ℝ)^r * r.factorial * (((r+1).choose r:ℝ)+1)

lemma whole {x : ℕ} (ok : b ≤ score P x L r) :
    b * size (layer L r) ≤ size ((layer L r).filter (safe P x)) := by
  rw [size,layer_card]
  by_cases z : L.choose r = 0
  · rw [z,Nat.cast_zero,mul_zero]
    exact size_nonneg _
  exact (le_div_iff₀ (by positivity : 0 < (L.choose r:ℝ))).mp ok

lemma one (pr : ShiftGap.Envelope.Good P) (dp : 0 < δ) (rp : 1 ≤ r)
    (eq : h = k+r+1) (th : t ≤ h) (tail : (h:ℝ)-t ≤ δ*h) (far : separated h n t)
    (ok : ∀ L : ℕ, δ*h ≤ (L:ℝ) → ∀ x, b ≤ score P x L r)
    (xs : s ∈ layer h (k+r)) :
    b * size (part h (viable h k n) s) ≤
      size (part h ((viable h k n).filter (safe P n)) s) + |b| * (δ*(h:ℝ)^r) := by
  rw [group_size xs,group xs n _ _ (fun _ sub => turn pr n sub)]
  by_cases small : size (EdgeLaw.choices h r n s) ≤ δ*(h:ℝ)^r
  · exact (mul_le_mul (le_abs_self _) small (size_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (size_nonneg _))
  have yes : s ∈ layer h (h-1) := by rwa [show h-1=k+r by omega]
  cases r with
  | zero => omega
  | succ m =>
    rcases far s yes with low|high
    · rw [EdgeLaw.choices,ite_eq_left low] at small ⊢
      have long : δ*h ≤ (run h s:ℝ) :=
        le_of_not_gt fun lt => small (short_small (run_le ..) lt.le m)
      exact (whole (ok _ long _)).trans (le_add_of_nonneg_right (by positivity))
    have ge : ¬value s < n := by
      intro lt
      rw [Nat.sub_eq_zero_of_le lt.le] at high
      exact (by positivity : 0 < (2:ℕ)^(t+1)).not_ge high
    rw [EdgeLaw.choices,ite_eq_right ge] at small
    exact (small (split_small (run_le ..) th tail high m)).elim

lemma aggregate (pr : ShiftGap.Envelope.Good P) (dp : 0 < δ) (rp : 1 ≤ r)
    (eq : h = k+r+1) (half : h ≤ 2*k) (lo : 2^h ≤ n)
    (th : t ≤ h) (tail : (h:ℝ)-t ≤ δ*h) (far : separated h n t)
    (ok : ∀ L : ℕ, δ*h ≤ (L:ℝ) → ∀ x, b ≤ score P x L r) :
    (b - |b| * δ*scale r) * size (viable h k n) ≤
      size ((viable h k n).filter (safe P n)) := by
  let F := (viable h k n).filter (safe P n)
  let active (s : Finset ℕ) := ∃ u ∈ viable h k n, belongs h s u
  have per (s) (xs : s ∈ layer h (k+r)) :
      b * size (part h (viable h k n) s) ≤
        size (part h F s) + flag (active s) * (|b| * (δ*(h:ℝ)^r)) := by
    by_cases m : active s
    · rw [yes m,one_mul]
      exact one pr dp rp eq th tail far ok xs
    have z : part h (viable h k n) s = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
      m ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    rw [no m,zero_mul,add_zero,z,show size (∅ : Finset (Finset ℕ)) = 0 by simp [size],mul_zero]
    exact size_nonneg _
  have a := sum_le_sum per
  rw [← mul_sum,partition (F:=viable h k n) (k:=k) (j:=r) (filter_subset ..) (by omega),
    sum_add_distrib,partition (F:=F) (k:=k) (j:=r)
      ((filter_subset ..).trans (filter_subset ..)) (by omega),← sum_mul,flag_sum] at a
  change b * size (viable h k n) ≤ size F + size (live h k r n) * (|b| * (δ*(h:ℝ)^r)) at a
  have cap := Screen.alphabet half r
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at cap
  have charge : size (live h k r n) * (h:ℝ)^r ≤ scale r * size (viable h k n) := by
    apply (mul_le_mul_of_nonneg_left cap (size_nonneg (live h k r n))).trans
    rw [← mul_assoc ((2:ℝ)^r),mul_left_comm (size (live h k r n))]
    apply (mul_le_mul_of_nonneg_left (costs eq lo)
      (by positivity : 0 ≤ (2:ℝ)^r * r.factorial)).trans_eq
    unfold scale
    ring
  change _ ≤ size F
  linarith only [a,mul_le_mul_of_nonneg_left charge (by positivity : 0 ≤ |b| * δ)]

#print axioms aggregate
end
end Budget.Mirror
