import LawRows

/-! Every late configuration has one, two or three large primes.
For three of them the product of the larger two lies below T. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma late_big (h : late (R^(286*k)) (R^(423*k)) A) (p : ℕ) (hp : p ∈ A) :
    R^(137*k) < p := by
  by_contra! small
  have u := Nat.mul_le_mul small (h.2 p hp)
  simp only [rad, mul_prod_erase _ (fun x => x) hp,← pow_add,
    show 137*k+286*k=423*k by omega] at u
  exact h.1.not_ge u

lemma late_rest (s : Deck k j R) (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) (ht : t ∈ A) : (A.erase t).card ≤ 2 := by
  by_contra! many
  obtain ⟨q,hq,r,hr,p,hp,qr,qp,rp⟩ := two_lt_card.mp many
  have sub : ({q,r,p} : Finset ℕ) ⊆ A.erase t := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hq,hr,hp⟩
  have e := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x : ℕ => x) sub
    (fun x hx _ => (pr x (mem_of_mem_erase hx)).pos)
  rw [prod_insert (by simp [qr,qp]),prod_insert (by simp [rp]),prod_singleton] at e
  have a := Nat.mul_le_mul (late_big h q (mem_of_mem_erase hq)).le (Nat.mul_le_mul
    (late_big h r (mem_of_mem_erase hr)).le (late_big h p (mem_of_mem_erase hp)).le)
  rw [← pow_add,← pow_add] at a
  have kp := s.kp
  have pos := s.big
  exact (Nat.pow_lt_pow_right (by omega : 1 < R)
    (by omega : 286*k < 137*k+(137*k+137*k))).not_ge (a.trans (e.trans (h.2 t ht)))

lemma late_size (s : Deck k j R) (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) : A.card ≤ 3 := by
  rcases A.eq_empty_or_nonempty with e|⟨p,hp⟩
  · simp [e]
  rw [← card_erase_add_one hp];exact Nat.succ_le_succ (late_rest s h pr hp)

def Large (k R z n : ℕ) :=
  (∃ a q, Row k R z n a q ∧ R^(423*k) < q) ∨
  (∃ a b q r, Duo k R z n a b q r) ∨
  (∃ a b c q r t, Trio k R z n a b c q r t)

lemma cases (s : Deck k j R) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k))
    (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) (hit : present 2 (mask (R^z) H) A n) : Large k R z n := by
  have non : A.Nonempty := by
    by_contra! e
    have u : 1 ≤ R^(423*k) := Nat.one_le_pow _ _ s.pos
    have v := h.1
    rw [e,rad,prod_empty] at v
    exact v.not_ge u
  let t := A.min' non
  have ht : t ∈ A := min'_mem A non
  have size := late_rest s h pr ht
  have make (q) (hq : q ∈ A) := row_of_hit cap lo hi (pr q hq) (late_big h q hq) (hit q hq)
  obtain ⟨c,ct⟩ := make t ht
  have l : R^(423*k) < t*rad (A.erase t) :=
    h.1.trans_eq (mul_prod_erase _ (fun x => x) ht).symm
  rcases le_or_gt (A.erase t).card 1 with small|big
  · rcases (A.erase t).eq_empty_or_nonempty with empty|ne
    · exact Or.inl ⟨c,t,ct,by simpa [empty,rad] using l⟩
    obtain ⟨r,eq⟩ := card_eq_one.mp (show (A.erase t).card = 1 by
      exact le_antisymm small (card_pos.mpr ne))
    have m := mem_erase.mp (show r ∈ A.erase t by rw [eq];simp)
    obtain ⟨b,br⟩ := make r m.2
    exact Or.inr (Or.inl ⟨c,b,t,r,ct,br,m.1.symm,by simpa [eq,rad] using l⟩)
  obtain ⟨q,r,qr,eq⟩ := card_eq_two.mp (show (A.erase t).card = 2 by omega)
  have qh := mem_erase.mp (show q ∈ A.erase t by rw [eq];simp)
  have rh := mem_erase.mp (show r ∈ A.erase t by rw [eq];simp)
  obtain ⟨a,aq⟩ := make q qh.2
  obtain ⟨b,br⟩ := make r rh.2
  exact Or.inr (Or.inr ⟨a,b,c,q,r,t,aq,br,ct,qr,qh.1,rh.1,
    min'_le _ _ qh.2,min'_le _ _ rh.2,by simpa [eq,rad,qr] using h.2 t ht⟩)

end
end PairBound.Law
