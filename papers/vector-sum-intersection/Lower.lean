import Base
import Mathlib.Data.Fintype.Prod
open Finset
namespace Two
abbrev Tile := Bool × Bool
def bit (a : Tile) (b : Bool) := if b then a.2 else a.1
def digit (q : ℕ) (a h : Tile) := if h.2 = bit a h.1 then q else 0
def rev (a : Tile) : Tile := (!a.1,!a.2)
theorem ds (q : ℕ) (a : Tile) : (supp (digit q a)).card ≤ 2 := by
  refine (card_le_card (t:={(false,a.1),(true,a.2)}) ?_).trans card_le_two
  rintro ⟨b,c⟩ h
  replace h := (mem_filter.mp h).2
  cases b <;> simp [digit,bit] at h ⊢ <;> split at h <;> simp_all
theorem dd (q : ℕ) (a h : Tile) : digit q a h + digit q (rev a) h ≤ q := by
  rcases a with ⟨a,b⟩;rcases h with ⟨c,d⟩
  cases c <;> cases d <;> cases a <;> cases b <;> simp [digit,rev,bit]
theorem dc (q : ℕ) (hq : 0 < q) (a b : Tile) (n : a ≠ b) :
    ∃ h, q < digit q a h + digit q (rev b) h := by
  have aux : ∃ c, bit a c ≠ bit b c := by
    by_contra bad
    apply n
    exact Prod.ext (Classical.byContradiction (fun k => bad ⟨false,k⟩))
      (Classical.byContradiction (fun k => bad ⟨true,k⟩))
  obtain ⟨c,h⟩ := aux
  have e : bit a c = bit (rev b) c := by
    have : bit (rev b) c = !(bit b c) := by cases c <;> rfl
    rw [this]; revert h; cases bit a c <;> cases bit b c <;> decide
  exact ⟨(c,bit a c),by simp [digit,e.symm,hq]⟩

def row (q : ℕ) (i : Fin (q-1)) (h : Tile) : ℕ :=
  if h.1 then 0 else if h.2 then q-(i.val+1) else i.val+1
def mirror (i : Tile) : Tile := (i.1,!i.2)
theorem short (x : Tile → ℕ) (z : ∀ c, x (true,c) = 0) : (supp x).card ≤ 2 := by
  refine (card_le_card (t:={(false,false),(false,true)}) ?_).trans card_le_two
  rintro ⟨b,c⟩ h
  cases b <;> cases c <;> simp [supp,z] at h ⊢
def many (q : ℕ) (hq : 0 < q) : System (Tile ⊕ Fin (q-1)) Tile q where
  x := Sum.elim (digit q) (row q)
  y := Sum.elim (fun a => digit q (rev a)) (fun i h => row q i (mirror h))
  sx := by rintro (a|i); exact ds q a; exact short _ (fun _ => rfl)
  sy := by rintro (a|i); exact ds q (rev a); exact short _ (fun _ => rfl)
  own := by
    rintro (a|i) h
    · exact dd q a h
    · rcases h with ⟨b,c⟩
      cases b <;> cases c <;> simp [row,mirror] <;> omega
  hit := by
    rintro (a|i) (b|j) n
    · exact dc q hq a b (fun e => n (congrArg Sum.inl e))
    · refine ⟨(false,a.1),?_⟩
      simp [digit,bit,row,mirror];split <;> omega
    · refine ⟨(false,(!b.1)),?_⟩
      simp [digit,bit,rev,row];split <;> omega
    · have ij : i.val ≠ j.val := fun h => n (congrArg Sum.inr (Fin.ext h))
      by_cases e : i.val < j.val
      · exact ⟨(false,true),by simp [row,mirror];omega⟩
      · exact ⟨(false,false),by simp [row,mirror];omega⟩

def stripe (q : ℕ) (a : Bool) (h : Tile) := if h.1 = a then q else 0
theorem ss (q : ℕ) (a : Bool) : (supp (stripe q a)).card ≤ 2 := by
  refine (card_le_card (t:={(a,false),(a,true)}) ?_).trans card_le_two
  rintro ⟨b,c⟩ h
  replace h := (mem_filter.mp h).2
  cases c <;> simp [stripe] at h ⊢ <;> split at h <;> simp_all
def six (q : ℕ) (hq : 0 < q) : System (Tile ⊕ Bool) Tile q where
  x := Sum.elim (digit q) (stripe q)
  y := Sum.elim (fun a => digit q (rev a)) (fun i => stripe q (!i))
  sx := by rintro (a|i); exact ds q a; exact ss q i
  sy := by rintro (a|i); exact ds q (rev a); exact ss q (!i)
  own := by
    rintro (a|i) h
    · exact dd q a h
    · rcases h with ⟨b,c⟩;cases b <;> cases i <;> simp [stripe]
  hit := by
    rintro (a|i) (b|j) n
    · exact dc q hq a b (fun e => n (congrArg Sum.inl e))
    · exact ⟨(!j,bit a (!j)),by simp [stripe,digit,hq]⟩
    · exact ⟨(i,bit (rev b) i),by simp [stripe,digit,hq]⟩
    · have eq : i = !j := by cases i <;> cases j <;> simp_all
      exact ⟨(i,false),by simp [stripe,eq,hq]⟩

theorem lower (q : ℕ) (hq : 0 < q) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (System I Tile q) ∧ Fintype.card I = max 6 (q+3) := by
  by_cases h : q+3 ≤ 6
  · exact ⟨_,inferInstanceAs (Fintype (Tile ⊕ Bool)),⟨six q hq⟩,by simp [Tile,max_eq_left h]⟩
  · exact ⟨_,inferInstanceAs (Fintype (Tile ⊕ Fin (q-1))),⟨many q hq⟩,by simp [Tile];omega⟩
end Two
#print axioms Two.lower
