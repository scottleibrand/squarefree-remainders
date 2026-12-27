import HorizonRows

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {L H k n p i j : ℕ}

/-- Expensive branch only. If at least m medium primes occur,
the direct union check must leave at least g positions untouched. -/
def coincidence (L H m g : ℕ) : Prop :=
  ∀ n, Odd n → 2^L < n → n < 2^H → m ≤ (medium L n).card → g ≤ (rest L n).card

def combinedChecks := coincidence 64 66 9 37 ∧ coincidence 66 69 11 18 ∧
  coincidence 69 72 13 18 ∧ coincidence 72 75 16 18 ∧ coincidence 75 78 18 18 ∧
  coincidence 78 83 19 18 ∧ coincidence 83 89 22 18

def through97 := joint 64 66 38 ∧ joint 66 69 38 ∧ joint 69 72 39 ∧
  joint 72 75 39 ∧ joint 75 78 40

lemma tile {t m g : ℕ} (u : joint L H t) (v : coincidence L H m g)
    (ll : L ≤ 79) (sum : t + m + 17 ≤ L) (ok : 18 ≤ g) :
    ∀ n, Odd n → 2^L < n → n < 2^H → 18 ≤ (rest L n).card := by
  intro n ho a b
  by_cases z : m ≤ (medium L n).card
  · exact ok.trans (v n ho a b z)
  have := jointAccount (n:=n) ll
  have := u n ho a b
  omega

lemma tileGeneral {m : ℕ} (v : coincidence L H m 18) (ll : L ≤ 257)
    (sum : 24 + Debt.allowance L + m + 17 ≤ L) :
    ∀ n, Odd n → 2^L < n → n < 2^H → 18 ≤ (rest L n).card := by
  intro n ho a b
  by_cases z : m ≤ (medium L n).card
  · exact v n ho a b z
  have := account n ll
  omega

lemma nextTile {c : ℕ} (odd : Odd n) (u : ∀ x, Odd x → 2^L < x → x < 2^H →
    18 ≤ (rest L x).card) (low : 2^L < n) (hpos : 0 < H) (len : L ≤ c)
    (missing : ∀ k ≤ c, 2^k < n → (rest k n).card < 18) : 2^H < n := by
  have ge : 2^H ≤ n := le_of_not_gt fun lt => (missing L len low).not_ge (u n odd low lt)
  have z : ¬2 ∣ n := by obtain ⟨v,hv⟩ := odd; omega
  exact lt_of_le_of_ne ge (fun eq => z (eq ▸ dvd_pow_self 2 hpos.ne'))

lemma reach83 {c : ℕ} (small : through97) (more : combinedChecks)
    (odd : Odd n) (big : 2^64 < n) (lo : 78 ≤ c)
    (missing : ∀ k ≤ c, 2^k < n → (rest k n).card < 18) : 2^83 < n := by
  obtain ⟨a,b,d,e,f⟩ := small
  obtain ⟨p,q,r,s,t,u,_⟩ := more
  have b1 := nextTile odd (tile a p (by decide) (by decide) (by decide)) big
    (by decide) (by omega : 64 ≤ c) missing
  have b2 := nextTile odd (tile b q (by decide) (by decide) (by decide)) b1
    (by decide) (by omega : 66 ≤ c) missing
  have b3 := nextTile odd (tile d r (by decide) (by decide) (by decide)) b2
    (by decide) (by omega : 69 ≤ c) missing
  have b4 := nextTile odd (tile e s (by decide) (by decide) (by decide)) b3
    (by decide) (by omega : 72 ≤ c) missing
  have b5 := nextTile odd (tile f t (by decide) (by decide) (by decide)) b4
    (by decide) (by omega : 75 ≤ c) missing
  exact nextTile odd (tileGeneral u (by decide) (by decide)) b5 (by decide) lo missing

theorem everywhere18 (small : through97) (more : combinedChecks)
    (odd : Odd n) (big : 2^64 < n) :
    ∃ L ≤ 89, 2^L < n ∧ 18 ≤ (rest L n).card := by
  by_contra! missing
  have h := reach83 small more odd big (by decide : 78 ≤ 89) missing
  obtain ⟨_,_,_,_,_,_,v⟩ := more
  have m := nextTile odd (tileGeneral v (by decide) (by decide)) h
    (by decide) (by decide : 83 ≤ 89) missing
  have := missing 89 le_rfl m
  have z := profile 89 n (by decide)
  rw [show Debt.allowance 89 = 22 by decide] at z
  omega

theorem mustSupply18 (small : through97) (more : combinedChecks)
    (odd : Odd n) (big : 2^64 < n) (fail : exhausted n) :
    ∃ L ≤ 89, 2^L < n ∧ 18 ≤ (beyond229 L n).card := by
  obtain ⟨L,l,fit,h⟩ := everywhere18 small more odd big
  exact ⟨L,l,fit,h.trans (required_outside odd fail fit (by omega))⟩

open FuturePair.Split FuturePair.Split.Kernel in
theorem seventeenMiddle (small : through97) (more : combinedChecks) (run : checked)
    (pairs : cleared 2048) (odd : Odd n) (big : 2^64 < n) (top : n < 2^80)
    (fail : exhausted n) :
    ∃ L ≤ 78, 2^L < n ∧ 17 ≤ (band L n 229 256).card ∧ 17 ≤ (pool L n 229 256).card := by
  have existsL : ∃ L ≤ 78, 2^L < n ∧ 18 ≤ (rest L n).card := by
    by_contra! missing
    have := reach83 small more odd big le_rfl missing
    omega
  obtain ⟨L,lim,legal,many⟩ := existsL
  have lim' : L ≤ 79 := by omega
  have one := atMostOne (h:=256) run pairs (by decide) odd big top fail lim' legal
  have t : (rest L n).card ≤ (rest L n \ band L n 229 256).card + (band L n 229 256).card :=
    card_le_card_sdiff_add_card
  have b : 17 ≤ (band L n 229 256).card := by omega
  exact ⟨L,lim,legal,b,b.trans (countPool odd fail legal lim')⟩

#print axioms everywhere18
#print axioms mustSupply18
#print axioms seventeenMiddle
end
end FuturePair.Size
