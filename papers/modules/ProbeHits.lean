import ProbeBlocked
import ProbeSumBase
import TowellAllConclusion

/-! The labelled score counts exactly the odd inputs without a successful shift. -/
namespace Probe
open Finset Filter Real
open TowellAllStatement (pool)
open TowellStatement (sample observed)
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}

lemma labelled (odd : Odd n) (hi : n ≤ X) (lo : ∀ s ∈ S, s < n ∧ Even s) :
    allHit (pool X) S (observed (pool X) S n) ↔ blocked S n := by
  have t := TowellComparison.complete_labels X n S (fun a m => (lo a m).1) hi
  constructor
  · intro h
    refine ⟨odd, fun a m free => ?_⟩
    obtain ⟨p,_,z⟩ := h a m
    obtain ⟨pr,_,_,dv⟩ := (t p a).mp z
    exact Nat.squarefree_iff_prime_squarefree.mp free p pr (by rwa [← sq])
  intro h a m
  have bad := h.2 a m
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,pr,dv⟩ := bad
  have gt : 2 < p := by
    by_contra! le
    have q := (dvd_mul_right p p).trans dv
    rw [le_antisymm le pr.two_le] at q
    have := Nat.odd_iff.mp (Nat.Odd.sub_even (lo a m).1.le odd (lo a m).2)
    omega
  have z := (t p a).mpr ⟨pr,gt,m,by rwa [sq]⟩
  exact ⟨p,(mem_product.mp (mem_filter.mp z).1).1,z⟩

lemma times (lp : 1 ≤ L) : 2^L = 2*2^(L-1) := by
  rw [← pow_succ',Nat.sub_add_cancel lp]

lemma odd_at (lp : 1 ≤ L) (i : ℕ) : Odd (2^L+1+2*i) := by
  exact ⟨2^(L-1)+i,by rw [times lp];omega⟩

lemma size_at (lp : 1 ≤ L) (l : i < 2^(L-1)) : 2^L+1+2*i < 2^(L+1) := by
  rw [pow_succ,times lp]
  omega

lemma sample_eq (lp : 1 ≤ L) (top : 2^(L+1) ≤ X) (ok : ∀ a ∈ S, a ≤ 2^L ∧ Even a) :
    sample (pool X) S (2^L+1) (2^(L-1)) (score (pool X) S) = band (blocked S) L := by
  have e : ((Ioc (2^L) (2^(L+1))).filter (blocked S)).card =
      ((range (2^(L-1))).filter (fun i => blocked S (2^L+1+2*i))).card := by
    symm
    apply card_bij (fun i _ => 2^L+1+2*i)
    · intro i m
      obtain ⟨l,u⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(size_at lp (mem_range.mp l)).le⟩,u⟩
    · intro i _ j _ e
      omega
    intro n m
    obtain ⟨l,z⟩ := mem_filter.mp m
    obtain ⟨h,u⟩ := mem_Ioc.mp l
    obtain ⟨j,g⟩ := z.1
    rw [pow_succ,times lp] at u
    rw [times lp] at h
    have w : 2^L+1+2*(j-2^(L-1)) = n := by rw [times lp];omega
    exact ⟨j-2^(L-1),mem_filter.mpr ⟨mem_range.mpr (by omega),w.symm ▸ z⟩,w⟩
  rw [band,e,← sum_boole,sample]
  apply sum_congr rfl
  intro i m
  have h := labelled (S:=S) (odd_at lp i) ((size_at lp (mem_range.mp m)).le.trans top)
    (fun s a => ⟨(ok s a).1.trans_lt (by omega),(ok s a).2⟩)
  simp only [score,h]

#print axioms labelled
#print axioms sample_eq

end
end Probe
