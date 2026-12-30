import Center
import Small
open Finset
namespace Two
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] {q : ℕ}
theorem upper (s : System I H q) : Fintype.card I ≤ max 6 (q+3) := by
  classical
  by_cases nc : ∀ i a b, a ≠ b → ¬ central s i a b
  · exact le_trans (small s nc) (le_max_left ..)
  push Not at nc
  obtain ⟨i,a,b,ne,c⟩ := nc
  let C := univ.filter (fun j => central s j a b)
  have ci : i ∈ C := mem_filter.mpr ⟨mem_univ _,c⟩
  have flipC (j) (h : central s j a b) : central (flip s) j a b :=
    ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
  let l := (edge s a b).card
  let r := (edge (flip s) a b).card
  have gaps (j) (h : j ∈ C) : l < s.x j a ∧ s.x j a + r < q := by
    have cc := (mem_filter.mp h).2
    have e : r < s.y j a := edge_gap (flip s) ne (flipC j cc)
    have := s.own j a
    exact ⟨edge_gap s ne cc,by omega⟩
  have bound : C.card ≤ q-l-r-1 := by
    refine card_le_card_of_injOn (fun j => s.x j a - l - 1) (t:=range (q-l-r-1)) ?_ ?_ |>.trans (card_range _).le
    · intro j m
      apply mem_range.mpr
      change s.x j a - l - 1 < q-l-r-1
      have := gaps j m
      omega
    · intro j hj k hk eq
      change s.x j a - l - 1 = s.x k a - l - 1 at eq
      by_contra n
      have cj := (mem_filter.mp hj).2
      have ck := (mem_filter.mp hk).2
      have gj := gaps j hj
      have gk := gaps k hk
      obtain ⟨u,v,uv,p,_,t,_,lt,gt,_⟩ := cross s n
      have e := pair _ (s.sx j) ne cj.1 cj.2.2.1 u p
      have f := pair _ (s.sx k) ne ck.1 ck.2.2.1 v t
      rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> first | contradiction | omega
  have sub : univ ⊆ C ∪ zero s a ∪ zero (flip s) a ∪ edge s a b ∪ edge (flip s) a b := by
    intro j _
    by_cases eq : i = j
    · subst j;exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ci)))
    have bj : 0 < s.x j b ∨ 0 < s.y j b := by
      rcases touch s ne c eq with v|v
      · exact Or.inl v.2.2
      · exact Or.inr v.2.1
    simp only [mem_union]
    by_cases za : s.x j a = 0
    · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨mem_univ _,za⟩))))
    by_cases ya : s.y j a = 0
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_univ _,ya⟩)))
    have x := Nat.pos_of_ne_zero za
    have y := Nat.pos_of_ne_zero ya
    by_cases zb : s.x j b = 0
    · exact .inr (mem_filter.mpr ⟨mem_univ _,y,x,by change 0 < s.y j b;omega,zb⟩)
    have t := Nat.pos_of_ne_zero zb
    by_cases yb : s.y j b = 0
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,x,y,t,yb⟩))
    exact .inl (.inl (.inl (.inl (mem_filter.mpr ⟨mem_univ _,x,y,t,Nat.pos_of_ne_zero yb⟩))))
  have cnt := card_le_card sub
  rw [card_univ] at cnt
  have add (S T : Finset I) := card_union_le S T
  have h1 := add C (zero s a)
  have h2 := add (C ∪ zero s a) (zero (flip s) a)
  have h3 := add (C ∪ zero s a ∪ zero (flip s) a) (edge s a b)
  have h4 := add (C ∪ zero s a ∪ zero (flip s) a ∪ edge s a b) (edge (flip s) a b)
  have z := zero_le s ne c
  have w := zero_le (flip s) ne (flipC i c)
  have g := gaps i ci
  unfold l r at bound g
  omega
end Two
#print axioms Two.upper
