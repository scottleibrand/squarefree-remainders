import PlusRate
import RepresentationRows

namespace PlusRow
open Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}


/-! As in Representation.fits, with an independent product budget.
The representative of the negative input can be arbitrarily large. -/
open ShiftGap.Branch (P)

lemma active (h : exceptional q) (rel : relevant L n q) : live q n := by
  obtain ⟨i,hi⟩ := rel
  have eq : 2^(1+i) ≡ n [MOD q^2] := (mem_filter.mp hi).2
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat] at eq
  exact (mem_powers h).mpr ⟨_,eq⟩

lemma budget {H : ℕ} (t : Tail r B δ) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (big : 2^(2*R) ≤ L) (low : weight B L n ≤ δ) :
    localBound (fun q => B < q) H (2^(2*L)) n (3*δ) := by
  intro s hs paid
  have pr := fun q (hq : q ∈ s) => (hs q hq).1
  let A := s.filter W
  have sel : A ⊆ s := filter_subset ..
  have exc (q) (hq : q ∈ A) : exceptional q := ⟨pr q (sel hq),(mem_filter.mp hq).2⟩
  let T := A.filter fun q => ¬ord q ≤ L
  have sub : T ⊆ A := filter_subset ..
  have pay : P T ≤ P s :=
    prod_le_prod_of_subset_of_one_le (sub.trans sel) (fun q hq _ => (pr q hq).1.pos)
  have out := long_cost rp big (pay.trans paid.le)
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
    rw [debit,yes (active (exc q mem) (hs q (sel mem)).2.2)]
  have add : ∑ q ∈ s, Orders.extra q ≤ 2*δ := by
    change ∑ q ∈ s, (if W q then 1/(ord q:ℝ) else 0) ≤ _
    rw [← sum_filter,← sum_filter_add_sum_filter_not A (fun q => ord q ≤ L)]
    change (∑ q ∈ U, 1/(ord q:ℝ)) + ∑ q ∈ T, 1/(ord q:ℝ) ≤ 2*δ
    linarith
  apply (sum_le_sum (fun q hq => majorant (pr q hq))).trans
  rw [sum_add_distrib]
  exact (add_le_add (t.ordinary s (fun q hq => ⟨pr q hq,(hs q hq).2.1⟩)) add).trans_eq (by ring)

end
end PlusRow
