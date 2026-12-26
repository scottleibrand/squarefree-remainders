import SlopeTest
import SlopeModelBase
import ProbeHits

/-! Restriction to the odd suffix on which all remainders are positive.
The omitted initial interval contributes no bad input by definition. -/
namespace Slope
open Finset TowellStatement
open TowellAllStatement (pool)
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {n s W L X Y b N : ℕ} {a : ℝ}

lemma clear_eq (odd : Odd n) (top : n ≤ X) (lo : ∀ s ∈ S, s < n) (ev : ∀ s ∈ S, Even s) :
    clear (pool X) S (observed (pool X) S n) = fine S n := by
  have t := TowellComparison.complete_labels X n S lo top
  ext u
  rw [clear,fine,mem_filter,mem_filter]
  refine and_congr_right fun hu => ?_
  constructor
  · intro ok
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pr dv
    have gt : 2 < p := by
      by_contra! le
      have q := (dvd_mul_right p p).trans dv
      rw [le_antisymm le pr.two_le] at q
      have := Nat.odd_iff.mp (Nat.Odd.sub_even (lo u hu).le odd (ev u hu))
      omega
    have z := (t p u).mpr ⟨pr,gt,hu,by rwa [sq]⟩
    exact ok p (mem_product.mp (mem_filter.mp z).1).1 z
  intro sf p _ z
  obtain ⟨pr,_,_,dv⟩ := (t p u).mp z
  exact Nat.squarefree_iff_prime_squarefree.mp sf p pr (by rwa [← sq])

/-- Which row sets compute the exact tests on all odd inputs up to X? -/
def displays (R : ℕ → Prop) (P : Finset ℕ) (X : ℕ) :=
  ∀ {n : ℕ} {S : Finset ℕ}, Odd n → n ≤ X → (∀ s ∈ S, s < n) → (∀ s ∈ S, Even s) →
    clear P S (observed P S n) = kept R S n

lemma squarefree_kept (S : Finset ℕ) (n : ℕ) : fine S n = kept Squarefree S n := by
  ext u
  simp only [fine,kept,mem_filter]

lemma squarefree_shortfall (a : ℝ) (W : ℕ) (S : Finset ℕ) :
    badLow a W S = shortfall Squarefree a W S := by
  funext n
  rw [badLow,shortfall,squarefree_kept]

lemma squarefree_display (X : ℕ) : displays Squarefree (pool X) X := by
  intro n S odd top lo ev
  exact (clear_eq odd top lo ev).trans (squarefree_kept S n)

lemma suffix_sample_for {R : ℕ → Prop} {P : Finset ℕ} (showing : displays R P X)
    (a : ℝ) (W : ℕ) (ev : ∀ s ∈ S, Even s)
    (start : b ∈ Ioc Y X) (odd : Odd b) (lo : ∀ s ∈ S, s < b)
    (first : ∀ n ∈ Ioc Y X, shortfall R a W S n → b ≤ n) :
    sample P S b ((X+2-b)/2) (low P S (a*W)) =
      (((Ioc Y X).filter (shortfall R a W S)).card:ℝ) := by
  let N := (X+2-b)/2
  have at_i (i : ℕ) : Odd (b+2*i) := by
    obtain ⟨d,e⟩ := odd
    exact ⟨d+i,by omega⟩
  have large (i : ℕ) (s : ℕ) (hs : s ∈ S) : s < b+2*i :=
    (lo s hs).trans_le (Nat.le_add_right ..)
  obtain ⟨bl,bu⟩ := mem_Ioc.mp start
  have size (i : ℕ) (hi : i ∈ range N) : b+2*i ≤ X := by
    have := mem_range.mp hi
    unfold N at this
    omega
  have eq : ((Ioc Y X).filter (shortfall R a W S)).card =
      ((range N).filter (fun i => shortfall R a W S (b+2*i))).card := by
    symm
    apply card_bij (fun i _ => b+2*i)
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,size i u⟩,v⟩
    · intro i _ j _ e
      omega
    intro n hn
    obtain ⟨u,v⟩ := mem_filter.mp hn
    have le := first n u v
    have up := (mem_Ioc.mp u).2
    have parity := Nat.odd_iff.mp v.1
    have bp := Nat.odd_iff.mp odd
    have e : b+2*((n-b)/2) = n := by omega
    exact ⟨(n-b)/2,mem_filter.mpr ⟨mem_range.mpr (by unfold N;omega),e.symm ▸ v⟩,e⟩
  rw [eq,← sum_boole,sample]
  apply sum_congr rfl
  intro i m
  have fit : (∀ s ∈ S, s < b+2*i) = True := eq_true (large i)
  simp only [low,showing (at_i i) (size i m) (large i) ev,shortfall,at_i i,fit,true_and]

/-- Either the count is zero or it is exactly a sample to which the
uniform comparison theorem applies. The largest shift may exceed 2^L. -/
lemma suffix_for {R : ℕ → Prop} {P : Finset ℕ} (a : ℝ) (W L : ℕ)
    (showing : displays R P (2^(L+1))) (ev : ∀ s ∈ S, Even s) :
    Probe.band (shortfall R a W S) L = 0 ∨
    ∃ b N : ℕ, Odd b ∧ (∀ s ∈ S, s < b) ∧ b+2*N ≤ 2^(L+1)+2 ∧ N ≤ 2^(L+1) ∧
      sample P S b N (low P S (a*W)) =
        Probe.band (shortfall R a W S) L := by
  let T := (Ioc (2^L) (2^(L+1))).filter (shortfall R a W S)
  by_cases ok : T.Nonempty
  · let b := T.min' ok
    obtain ⟨i,bad⟩ := mem_filter.mp (min'_mem T ok)
    have m : b ∈ Ioc (2^L) (2^(L+1)) := i
    obtain ⟨l,r⟩ := mem_Ioc.mp m
    exact Or.inr ⟨b,(2^(L+1)+2-b)/2,bad.1,bad.2.1,by omega,by omega,
      suffix_sample_for showing a W ev m bad.1 bad.2.1
        (fun _ hi v => min'_le _ _ (mem_filter.mpr ⟨hi,v⟩))⟩
  left
  change (T.card:ℝ) = 0
  rw [not_nonempty_iff_eq_empty.mp ok,card_empty,Nat.cast_zero]

lemma suffix_sample (a : ℝ) (W : ℕ) (ev : ∀ s ∈ S, Even s)
    (start : b ∈ Ioc Y X) (odd : Odd b) (lo : ∀ s ∈ S, s < b)
    (first : ∀ n ∈ Ioc Y X, badLow a W S n → b ≤ n) :
    sample (pool X) S b ((X+2-b)/2) (low (pool X) S (a*W)) =
      (((Ioc Y X).filter (badLow a W S)).card:ℝ) := by
  rw [squarefree_shortfall] at first ⊢
  exact suffix_sample_for (squarefree_display X) a W ev start odd lo first

lemma suffix (a : ℝ) (W L : ℕ) (ev : ∀ s ∈ S, Even s) :
    Probe.band (badLow a W S) L = 0 ∨
    ∃ b N : ℕ, Odd b ∧ (∀ s ∈ S, s < b) ∧ b+2*N ≤ 2^(L+1)+2 ∧ N ≤ 2^(L+1) ∧
      sample (pool (2^(L+1))) S b N (low (pool (2^(L+1))) S (a*W)) =
        Probe.band (badLow a W S) L := by
  rw [squarefree_shortfall]
  exact suffix_for a W L (squarefree_display _) ev

#print axioms clear_eq
#print axioms suffix_for
#print axioms suffix

end
end Slope
