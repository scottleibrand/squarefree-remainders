import ProbeRate
import ProbeSum
import ProbeSymmetry
import ProbeStatement
import CutoffStatement

/-! Two strips with at most K tests each. The central part is charged once. -/
namespace Probe
open Finset Filter Real
open TowellAllStatement (pool)
open TowellStatement (sample observed)
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}
open PowerStatement (U H)
open ProbeStatement (fails)
open CutoffStatement (misses)

def lower (W k : ℕ) := (Ioc 0 W).image (lowShift W k)
def upper (W k : ℕ) := (Ioc 0 W).image (highShift k)

lemma low_ok (pos : 1 ≤ k) (cap : k ≤ K) : valid (lower W k) (W+K) := by
  refine ⟨card_image_le.trans (by simp),?_⟩
  intro a m
  obtain ⟨e,q,rfl⟩ := mem_image.mp m
  have u := low_info pos (by omega : W+k ≤ W+K) q
  exact ⟨u.1.le,u.2⟩

lemma high_ok (wide : W ≤ k) (cap : k+2 ≤ W+K) : valid (upper W k) (W+K) := by
  refine ⟨card_image_le.trans (by simp),?_⟩
  intro a m
  obtain ⟨e,q,rfl⟩ := mem_image.mp m
  have u := high_info (by omega : W ≤ k+1) cap q
  exact ⟨u.1.le,u.2⟩

lemma actual_height (m : n ∈ Ioc (2^L) (2^(L+1))) (odd : Odd n) : H n = L := by
  obtain ⟨l,h⟩ := mem_Ioc.mp m
  have lt : n < 2^(L+1) := lt_of_le_of_ne h (by
    rw [pow_succ]
    rw [Nat.odd_iff] at odd
    omega)
  unfold H
  have q := Nat.log_lt_of_lt_pow odd.pos.ne' lt
  have u := Nat.le_log_of_pow_le (by decide) l.le
  omega

lemma alternatives (m : n ∈ Ioc (2^(W+K)) (2^(W+K+1))) (z : fails n) :
    misses K K n ∨ (∃ k ∈ Icc 1 K, blocked (lower W k) n) ∨
      (∃ k ∈ Ico W (W+K-1), blocked (upper W k) n) := by
  obtain ⟨odd,k,pos,fit,zero⟩ := z
  have ht := actual_height m odd
  by_cases left : k < K
  · refine .inr (.inl ⟨k,mem_Icc.mpr ⟨pos,left.le⟩,odd,?_⟩)
    intro a ma
    obtain ⟨e,q,rfl⟩ := mem_image.mp ma
    exact low_failure odd pos (by omega : W+k ≤ H n) zero q
  by_cases right : k+K ≤ H n
  · exact .inl ⟨k,by omega,right,zero⟩
  refine .inr (.inr ⟨k,mem_Ico.mpr (by omega),odd,?_⟩)
  intro a ma
  obtain ⟨e,q,rfl⟩ := mem_image.mp ma
  exact high_failure odd (by omega : W ≤ k+1) fit zero q

lemma union_cost (L : ℕ) (I : Finset ℕ) (F : ℕ → ℕ → Prop) (nn : 0 ≤ C)
    (cap : I.card ≤ K) (cost : ∀ j ∈ I, band (F j) L ≤ C) :
    band (fun n => ∃ j ∈ I, F j n) L ≤ K*C := by
  let t := Ioc (2^L) (2^(L+1))
  generalize eq : (fun n => ∃ j ∈ I, F j n) = P
  have sub : t.filter P ⊆ I.biUnion (fun j => t.filter (F j)) := by
    intro n m
    obtain ⟨u,v⟩ := mem_filter.mp m
    rw [← eq] at v
    obtain ⟨j,l,e⟩ := v
    exact mem_biUnion.mpr ⟨j,l,mem_filter.mpr ⟨u,e⟩⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  have g := sum_le_sum cost
  rw [sum_const,nsmul_eq_mul] at g
  exact h.trans (g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) nn))

lemma either_cost (L : ℕ) (F G : ℕ → Prop) :
    band (fun n => F n ∨ G n) L ≤ band F L + band G L := by
  let t := Ioc (2^L) (2^(L+1))
  generalize eq : (fun n => F n ∨ G n) = P
  have sub : t.filter P ⊆ t.filter F ∪ t.filter G := by
    intro n m
    obtain ⟨u,e⟩ := mem_filter.mp m
    rw [← eq] at e
    exact mem_union.mpr (e.imp (fun a => mem_filter.mpr ⟨u,a⟩) (fun a => mem_filter.mpr ⟨u,a⟩))
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.cast_add] at h
  exact h

#print axioms alternatives
#print axioms union_cost

end
end Probe
