import HorizonLimit

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {L H k n p i j : ℕ}

def beyond229 (L n : ℕ) := (range n).filter fun p =>
  p.Prime ∧ 229 < p ∧ ∃ e ∈ Icc 1 L, 2^e < n ∧ p^2 ∣ n-2^e

lemma no_second (hp : Allowed p) (gt : 229 < p) (u : i < j) (top : j < 257)
    (h : Hit p n (1+i)) (g : Hit p n (1+j)) : False := by
  have dist := Fresh.distance hp u top h g
  have le := Nat.le_of_dvd (by omega : 0 < j-i) dist
  unfold Fresh.space at le
  split_ifs at le <;> omega

lemma required_outside (odd : Odd n) (fail : exhausted n)
    (fit : 2^L < n) (lim : L ≤ 257) :
    (rest L n).card ≤ (beyond229 L n).card := by
  obtain ⟨f,hf⟩ := select odd fail fit
  have ok (i) (mi : i ∈ rest L n) : i < L ∧ Allowed (f i) ∧
      229 < f i ∧ Hit (f i) n (1+i) := by
    have ih := mem_range.mp (mem_filter.mp mi).1
    obtain ⟨hp,h⟩ := hf i ih
    exact ⟨ih,hp,lt_of_not_ge fun le => (mem_filter.mp mi).2 ⟨_,hp,le,h⟩,h⟩
  apply card_le_card_of_injOn f
  · intro i mi
    obtain ⟨u,hp,g,x⟩ := ok _ mi
    have legal := (Nat.pow_le_pow_right (n:=2) (by decide) (show 1+i ≤ L by omega)).trans_lt fit
    have dv := (Nat.modEq_iff_dvd' legal.le).mp x
    have cost := Nat.le_of_dvd (Nat.sub_pos_of_lt legal) dv
    have price : f i ≤ f i^2 := by rw [sq];exact Nat.le_mul_of_pos_left _ hp.1.pos
    have pos : 0 < (2:ℕ)^(1+i) := by positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp.1,g,1+i,
      mem_Icc.mpr ⟨by omega,by omega⟩,legal,dv⟩
  intro i mi j mj eq
  obtain ⟨u,hp,g,x⟩ := ok _ mi
  obtain ⟨v,_,_,y⟩ := ok _ mj
  rw [← eq] at y
  rcases lt_trichotomy i j with a|a|a
  · exact (no_second hp g a (by omega) x y).elim
  · exact a
  exact (no_second hp g a (by omega) y x).elim

theorem must_supply (old : checks) (prev : jointChecks) (wide : screen 78 83 22)
    (odd : Odd n) (big : 2^64 < n) (fail : exhausted n) :
    ∃ L ≤ 83, 2^L < n ∧ 14 ≤ (beyond229 L n).card := by
  obtain ⟨L,l,fit,h⟩ := everywhere old prev wide odd big
  exact ⟨L,l,fit,h.trans (required_outside odd fail fit (by omega))⟩

#print axioms must_supply
end
end FuturePair.Size
