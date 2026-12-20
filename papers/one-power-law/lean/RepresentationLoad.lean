import RepresentationWalk
import RepresentationTail

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Only a small mass of the primes above the cutoff is active.
The statement uses a product budget and holds uniformly in the shift. -/
open ShiftGap.Branch (P)

def weight (B L n : ℕ) := ∑ q ∈ shortSet L with B < q, debit q n
def cheap (B : ℕ) (δ : ℝ) (n : ℕ) :=
  localBound (fun q => B < q) (length n) n n (3*δ)

lemma weight_nn (B L n : ℕ) : 0 ≤ weight B L n := sum_nonneg fun _ _ => debit_nn ..

lemma long_cost (rp : 0 < R) (big : 2^(2*R) ≤ L) (paid : P S ≤ 2^(2*L))
    (h : ∀ q ∈ S, exceptional q ∧ L < ord q) :
    ∑ q ∈ S, 1/(ord q:ℝ) ≤ 1/R := by
  have count : R*S.card ≤ L := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    calc
      _ = ∏ _ ∈ S, (2:ℕ)^(2*R) := by rw [prod_const,← pow_mul];ring
      _ ≤ P S := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun q hq => big.trans (le_of_lt ((h q hq).2.trans (short (h q hq).1))))
      _ ≤ _ := paid
  have lp : (0:ℝ)<L := by exact_mod_cast (lt_of_lt_of_le (by positivity) big)
  have rr : (0:ℝ)<R := by positivity
  calc
    _ ≤ ∑ _ ∈ S, 1/(L:ℝ) := sum_le_sum fun q hq =>
      one_div_le_one_div_of_le lp (by exact_mod_cast (h q hq).2.le)
    _ = size S * (1/L) := sum_scale ..
    _ ≤ _ := by
      have bd : (R:ℝ)*size S ≤ L := by unfold size;exact_mod_cast count
      field_simp
      nlinarith

lemma fits (t : Tail r B δ) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (big : 2^(2*R) ≤ L) (le : n ≤ 2^(2*L)) (low : weight B L n ≤ δ) : cheap B δ n := by
  intro s hs paid
  have pr := fun q (hq : q ∈ s) => (hs q hq).1
  let A := s.filter W
  have sel : A ⊆ s := filter_subset ..
  have exc (q) (hq : q ∈ A) : exceptional q := ⟨pr q (sel hq),(mem_filter.mp hq).2⟩
  let T := A.filter fun q => ¬ord q ≤ L
  have sub : T ⊆ A := filter_subset ..
  have pay : P T ≤ P s :=
    prod_le_prod_of_subset_of_one_le (sub.trans sel) (fun q hq _ => (pr q hq).1.pos)
  have out := long_cost rp big (pay.trans (paid.le.trans le))
    (fun q hq => ⟨exc _ (sub hq),lt_of_not_ge (mem_filter.mp hq).2⟩)
  let U := A.filter fun q => ord q ≤ L
  have within : U ⊆ (shortSet L).filter (fun q => B < q) := by
    intro q hq
    obtain ⟨mem,hi⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨shortMem.mpr ⟨exc q mem,hi⟩,(hs q (sel mem)).2.1⟩
  have inside : ∑ q ∈ U, 1/(ord q:ℝ) ≤ weight B L n := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun q => debit q n) within
      (fun _ _ _ => debit_nn ..))
    apply sum_le_sum
    intro q hq
    have mem := (mem_filter.mp hq).1
    rw [debit,yes (live_of (exc q mem) (hs q (sel mem)).2.2)]
  have add : ∑ q ∈ s, Orders.extra q ≤ 2*δ := by
    change ∑ q ∈ s, (if W q then 1/(ord q:ℝ) else 0) ≤ _
    rw [← sum_filter,← sum_filter_add_sum_filter_not A (fun q => ord q ≤ L)]
    change (∑ q ∈ U, 1/(ord q:ℝ)) + ∑ q ∈ T, 1/(ord q:ℝ) ≤ 2*δ
    linarith
  apply (sum_le_sum (fun q hq => majorant (pr q hq))).trans
  rw [sum_add_distrib]
  exact (add_le_add (t.ordinary s (fun q hq => ⟨pr q hq,(hs q hq).2.1⟩)) add).trans_eq (by ring)

end
end Representation
