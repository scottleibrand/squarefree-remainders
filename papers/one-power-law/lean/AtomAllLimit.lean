import AtomOdd
import AtomAllQuestion

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The perfect-success product always has a limit. It is
positive precisely when the activation series converges. -/

lemma all_form (B : ℕ) :
    allProduct B = (∏ p ∈ primes B, (1-weight p))/2 := by
  unfold allProduct
  congr 1
  symm
  apply prod_subset (filter_subset ..)
  intro p h out
  have no : ¬(Nat.Prime p ∧ 2 < p) := fun a => out (mem_filter.mpr ⟨h,a⟩)
  rw [weight,ite_eq_right no,sub_zero]

lemma product_pos (B : ℕ) : 0 < allProduct B := by
  rw [all_form]
  exact half_pos (prod_pos fun _ h => sub_pos.mpr (weight_lt (prime_mem.mp h).1))

lemma product_anti : Antitone allProduct := by
  intro a b le
  rw [all_form,all_form]
  have sel : primes a ⊆ primes b :=
    fun _ h => prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans le⟩
  rw [← prod_sdiff sel]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_of_le_one_left (prod_nonneg fun _ h => (sub_pos.mpr
    (weight_lt (prime_mem.mp h).1)).le) ((prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun _ h => (sub_pos.mpr
    (weight_lt (prime_mem.mp (mem_sdiff.mp h).1).1)).le) (fun p _ => sub_le_self _ (weight_nn p))).trans_eq (by simp))

lemma reciprocal_bound (sel : ∀ p ∈ S, Allowed p) :
    (∏ p ∈ S, (1-weight p)) * (1+∑ p ∈ S, weight p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S out ih =>
    have h : ∀ p ∈ S, Allowed p := fun q hq => sel q (mem_insert_of_mem hq)
    have lo := weight_nn p
    have su := sum_nonneg (s:=S) fun q _ => weight_nn q
    have pr := prod_nonneg (s:=S) fun q hq => (sub_pos.mpr (weight_lt (h q hq))).le
    rw [prod_insert out,sum_insert out,mul_comm (1-weight p),mul_assoc]
    apply le_trans _ (ih h)
    apply mul_le_mul_of_nonneg_left _ pr
    nlinarith

theorem product_limit : ∃ c : ℝ, 0 ≤ c ∧ Tendsto allProduct atTop (𝓝 c) ∧
    (0 < c ↔ Summable weight) := by
  have h := tendsto_atTop_ciInf product_anti (show BddBelow (Set.range allProduct) from
    ⟨0,by rintro _ ⟨B,rfl⟩; exact (product_pos B).le⟩)
  let c := ⨅ i, allProduct i
  refine ⟨c,ge_of_tendsto h (Eventually.of_forall fun B => (product_pos B).le),h,?_⟩
  constructor
  · intro cp
    apply summable_of_sum_le (show 0 ≤ weight from weight_nn) (c:=1/(2*c))
    intro S
    let B := S.sup id
    have low : c ≤ allProduct B :=
      ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact (product_pos i).le⟩ B
    have le : ∑ p ∈ S, weight p ≤ ∑ p ∈ primes B, weight p := by
      rw [weight_sum]
      refine (sum_congr rfl (g:=weight) fun p hp =>
        (weight_eq (mem_filter.mp hp).2).symm).trans_le ?_
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => weight_nn p)
      intro p hp
      exact prime_mem.mpr ⟨(mem_filter.mp hp).2, le_sup (f:=id) (mem_filter.mp hp).1⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    rw [all_form] at low
    refine le_trans ?_ (reciprocal_bound (S:=primes B) fun _ hq => (prime_mem.mp hq).1)
    exact mul_le_mul (by linarith only [low]) (le_add_of_nonneg_of_le zero_le_one le)
      (sum_nonneg fun _ _ => weight_nn _) (by linarith only [low,cp])
  intro su
  obtain ⟨a,ap,D,b⟩ := product_floor su
  apply (half_pos ap).trans_le
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop D] with B bd
  rw [all_form]
  exact div_le_div_of_nonneg_right (b B bd) (by norm_num)

end
end LocalLaw
