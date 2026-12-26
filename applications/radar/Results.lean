import Bits
import Selection

open Finset
namespace Radar

/-- For any integer arrays covering exactly [0,M), maximize the number of
four-element transmitter subsets which still cover that same interval.
The bound is attained with consecutive receivers. -/
theorem fourActive (n r M : ℕ) (hn : 4 ≤ n) (room : n+r ≤ M+1)
    (big : 3*r < M) (small : M ≤ 4*r) :
    (∀ R P : Sites, R.card = r → P.card = n → sums R P = range M →
      (selections R P M 4).card ≤ optimum (n-2) (4*r+1-M)) ∧
    (∃ P : Sites, P.card = n ∧ sums (range r) P = range M ∧
      (selections (range r) P M 4).card = optimum (n-2) (4*r+1-M)) := by
  obtain ⟨up,att⟩ := four n r M hn room big small
  constructor
  · intro R P hr hp eq
    obtain ⟨T,L,d,l,w,c⟩ := normalize (by omega : 2 ≤ P.card) (by omega) eq
    rw [← w, count d l (by omega) 2]
    exact up R T L d hr (by omega)
  obtain ⟨T,d,c,e⟩ := att
  have l : 0 < M-r := by omega
  exact ⟨physical T (M-r),(physicalCard d.inside l).trans c,(sums_valid ..).mpr d.full,
    (count d l (by omega) 2).trans e⟩

theorem belowSeven (R P : Sites) (n : P.card = 25) (eq : sums R P = range 1594)
    (k : ℕ) (hk : k < 7) : (selections R P 1594 k).card < 2^15 := by
  by_cases low : k < 2
  · have h : (selections R P 1594 k).card ≤ (P.powersetCard k).card := card_filter_le _ _
    rw [card_powersetCard,n] at h
    have b : ∀ i : Fin 2, Nat.choose 25 i.val < 2^15 := by decide
    exact h.trans_lt (b ⟨k,low⟩)
  obtain ⟨T,L,d,l,w,c⟩ := normalize (by omega : 2 ≤ P.card) (by decide) eq
  rw [← w,show k = k-2+2 by omega,count d l (by decide)]
  exact (smallCodes (by omega : T.card = 23) (by omega)).trans_lt (by decide)

theorem spacedSeven (P : Sites) (d : ℕ) (pos : 0 < d) (n : P.card = 25)
    (eq : sums (uniform d) P = range 1594) :
    (selections (uniform d) P 1594 7).card ≤ 32395 := by
  obtain ⟨T,L,lay,l,w,c⟩ := normalize (by omega : 2 ≤ P.card) (by decide) eq
  rw [← w,count lay l (by decide) 5]
  exact uniformMax pos (by omega) lay

/-- Fifteen fixed selection bits require seven active transmitters if the
receivers can have gaps and eight if receivers form an arithmetic progression.
The two constructions have different physical apertures. -/
theorem fifteenBits :
    (∀ R P : Sites, R.card = 531 → P.card = 25 → sums R P = range 1594 →
      ∀ k : ℕ, 2^15 ≤ (selections R P 1594 k).card → 7 ≤ k) ∧
    (∀ P : Sites, ∀ d : ℕ, 0 < d → P.card = 25 → sums (uniform d) P = range 1594 →
      ∀ k : ℕ, 2^15 ≤ (selections (uniform d) P 1594 k).card → 8 ≤ k) ∧
    (∃ R P : Sites, R.card = 531 ∧ P.card = 25 ∧ sums R P = range 1594 ∧
      (selections R P 1594 7).card = 32896 ∧ 2^15 ≤ (selections R P 1594 7).card) ∧
    (∃ P : Sites, P.card = 25 ∧ sums (uniform 1) P = range 1594 ∧
      (selections (uniform 1) P 1594 7).card = 32395 ∧
      (selections (uniform 1) P 1594 8).card = 99561 ∧
      2^15 ≤ (selections (uniform 1) P 1594 8).card) := by
  obtain ⟨dn,ds,gn,gs,gr,gv,dv,wg,w7,w8⟩ := witnesses
  have gl : Layout gaps oddTx 48 1594 := ⟨gs,gv⟩
  have dl : Layout (range 531) dense 1063 1594 := ⟨ds,dv⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro R P _ n eq k h
    exact le_of_not_gt (fun l => (belowSeven R P n eq k l).not_ge h)
  · intro P d pos n eq k h
    have hk : 7 ≤ k := le_of_not_gt (fun l => (belowSeven _ P n eq k l).not_ge h)
    by_cases seven : k=7
    · subst k;have := spacedSeven P d pos n eq;omega
    omega
  · refine ⟨gaps,physical oddTx 48,gr,?_,(sums_valid ..).mpr gv,?_⟩
    · rw [physicalCard gs (by decide),gn]
    rw [count gl (by decide) (by decide) 5,wg];decide
  · rw [show uniform 1 = range 531 by simp [uniform]]
    refine ⟨physical dense 1063,?_,(sums_valid ..).mpr dv,?_⟩
    · rw [physicalCard ds (by decide),dn]
    rw [count dl (by decide) (by decide) 5,count dl (by decide) (by decide) 6,w7,w8]
    decide
end Radar
#print axioms Radar.fourActive
#print axioms Radar.fifteenBits
