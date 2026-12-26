import Rankin

/-! Arbitrarily small total outgoing weight. This absorbs the loss when the
next test is needed by only a positive fraction of the current population. -/
namespace ShiftGap.Rankin
open Finset Real Filter
noncomputable section
open scoped Classical

def thin (F : Finset ℕ) (σ β : ℝ) :=
  ∀ S : Finset ℕ, ∑ q ∈ S, w σ q / discount F q ≤ β

theorem exists_thin {σ β : ℝ} (h : 1 < σ) (hp : 0 < β) : ∃ F, thin F σ β := by
  have su : Summable (w σ) := Real.summable_one_div_nat_rpow.mpr h
  let W := ∑' q, w σ q
  have pick : ∀ᶠ F : Finset ℕ in atTop, W-β/2 < ∑ q ∈ F, w σ q :=
    (tendsto_order.mp su.hasSum).1 _ (by change W-β/2 < W;linarith)
  obtain ⟨n,large⟩ := exists_nat_gt (W/(β/2))
  obtain ⟨F,big,small⟩ := ((eventually_ge_atTop (range n)).and pick).exists
  have lots : W ≤ (β/2)*cost F := by
    rw [div_lt_iff₀ (by positivity)] at large
    have c : (n:ℝ) ≤ F.card := by exact_mod_cast (card_range n) ▸ (card_le_card big)
    have le : (n:ℝ) ≤ cost F := by unfold cost;linarith [Nat.cast_nonneg (α:=ℝ) F.card]
    exact large.le.trans ((mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ β/2)).trans_eq
      (mul_comm ..))
  refine ⟨F,fun S => ?_⟩
  rw [← sum_inter_add_sum_sdiff S F]
  have head : ∑ q ∈ S ∩ F, w σ q / discount F q ≤ β/2 := by
    calc
      _ = (∑ q ∈ S ∩ F, w σ q) / cost F := by
        simp only [div_eq_mul_inv,sum_mul]
        apply sum_congr rfl
        intro q hq
        rw [discount,ite_eq_left (mem_inter.mp hq).2]
      _ ≤ _ := by
        apply (div_le_iff₀ (cost_pos F)).mpr
        exact (su.sum_le_tsum _ (fun _ _ => by unfold w;positivity)).trans lots
  have tail : ∑ q ∈ S \ F, w σ q / discount F q ≤ β/2 := by
    have full : ∑ q ∈ S \ F, w σ q + ∑ q ∈ F, w σ q ≤ W := by
      rw [← sum_union sdiff_disjoint]
      exact su.sum_le_tsum _ (fun _ _ => by unfold w;positivity)
    apply le_trans _ (by linarith : ∑ q ∈ S \ F, w σ q ≤ β/2)
    exact sum_le_sum (fun q hq => by rw [discount,ite_eq_right (mem_sdiff.mp hq).2,div_one])
  linarith

lemma thin_bound {F s S : Finset ℕ} {σ β : ℝ} (ok : thin F σ β)
    (un : ∀ q ∈ S, q ∉ s) :
    ∑ q ∈ S, bill F σ (insert q s) ≤ bill F σ s * β := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (ok S) (bill_nn F σ s))
  rw [mul_sum]
  exact sum_le_sum (fun q hq => le_of_eq (bill_insert _ _ (un q hq)))

/-- If every row has at least a fraction β of its entries set, one
column sees at least a fraction β of the rows. -/
theorem column {A I : Finset ℕ} (non : I.Nonempty) (P : ℕ → ℕ → Prop)
    {β : ℝ} (rows : ∀ n ∈ A, I.card * β ≤ ((I.filter (P n)).card:ℝ)) :
    ∃ i ∈ I, A.card * β ≤ ((A.filter (fun n => P n i)).card:ℝ) := by
  by_contra! small
  have eq : ∑ n ∈ A, ((I.filter (P n)).card:ℝ) =
      ∑ i ∈ I, ((A.filter (fun n => P n i)).card:ℝ) := by
    simp_rw [← sum_boole]
    rw [sum_comm]
  have low := sum_le_sum rows
  rw [eq,sum_const,nsmul_eq_mul] at low
  have up := sum_lt_sum_of_nonempty non small
  rw [sum_const,nsmul_eq_mul] at up
  exact (ne_of_lt (low.trans_lt up)) (by ring)

end
end ShiftGap.Rankin
