-- Connecting a threshold system to Patkós--Tuza--Vizer (PTV).
-- All inequalities are coordinatewise. A hit in the chosen direction
-- lifts whenever the shift of the hitting plan is at least the other shift.
namespace Bridge

def complement (m d : Nat) := if d = 0 then 0 else m+1-d

theorem hit (m d x : Nat) (hd : d ≤ m) (hx : x ≤ m) :
    (0 < d ∧ d ≤ x) ↔ m+1 ≤ x + complement m d := by
  unfold complement
  split <;> omega

def left (m s x d : Nat) := if x = 0 then 0 else if d = 0 then 2*m else x+s
def right (m s x d : Nat) := if d = 0 then 0 else 2*m-left m s x d

theorem saturated {m s x d : Nat} (hs : s < m) (hx : x ≤ m) :
    left m s x d + right m s x d = (if x = 0 ∧ d = 0 then 0 else 2*m) := by
  unfold right left
  repeat' split
  all_goals omega

theorem oriented {m s t x d y e : Nat} (hs : s < m) (ht : t ≤ s)
    (hy : y ≤ m) (own : 0 < e → y < e)
    (cross : 0 < e ∧ e ≤ x) :
    2*m+1 ≤ left m s x d + right m t y e := by
  unfold right left
  repeat' split
  all_goals omega

theorem copies {m s t x d : Nat} (ht : t < s)
    (both : 0 < x ∧ 0 < d) :
    2*m+1 ≤ left m s x d + right m t x d := by
  unfold right left
  repeat' split
  all_goals omega

-- Full grid with complementary demands: at least one cross direction.
theorem weak {H : Type} {m : Nat} (x y : H → Nat)
    (a : ∀ h, x h ≤ m) (b : ∀ h, y h ≤ m) (ne : x ≠ y) :
    ∃ h, m+1 ≤ x h + (m-y h) ∨ m+1 ≤ y h + (m-x h) := by
  apply Classical.byContradiction
  intro bad
  apply ne
  funext h
  have t := a h
  have u := b h
  have v : ¬ (m+1 ≤ x h + (m-y h) ∨ m+1 ≤ y h + (m-x h)) :=
    fun p => bad ⟨h,p⟩
  omega
end Bridge
#print axioms Bridge.hit
#print axioms Bridge.saturated
#print axioms Bridge.oriented
#print axioms Bridge.copies
#print axioms Bridge.weak
