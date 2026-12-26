import LawLarge

/-! Count possible late sets at a single integer by encoding each
as three observed primes with repetitions. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def reports (P : Finset ℕ) (G : ℕ) (H : Finset ℕ) (n : ℕ) :=
  P.filter fun q => n%(q^2) ∈ mask G H q

def lists (P : Finset ℕ) (k R z : ℕ) (H : Finset ℕ) (n : ℕ) :=
  P.powerset.filter fun A => late (R^(286*k)) (R^(423*k)) A ∧ present 2 (mask (R^z) H) A n

lemma reports_card (s : Deck k j R) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    (reports P (R^z) H n).card ≤ R^3 := by
  let cond (q a : ℕ) := a ∈ H ∧ q ∣ n-R^z*a
  apply (select (Icc 0 R) cond R _ _).trans
  · have rp := s.big
    rw [Nat.card_Icc,Nat.sub_zero,pow_succ' R 2]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · intro q hq
    obtain ⟨a,ha,e⟩ := mem_image.mp (mem_filter.mp hq).2
    have div := (Nat.modEq_iff_dvd' (lo a ha).le).mp e
    exact ⟨a,mem_Icc.mpr ⟨Nat.zero_le _,cap a ha⟩,ha,(dvd_pow_self q (by decide : 2 ≠ 0)).trans div⟩
  intro a _ V _ obs
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · simp [e]
  have lt := lo a (obs q hq).1
  have sub : V ⊆ (n-R^z*a).divisors :=
    fun p hp => Nat.mem_divisors.mpr ⟨(obs p hp).2,by omega⟩
  exact (card_le_card sub).trans (Deck_cap s _ (by omega) (by omega))

lemma encode {W : Finset ℕ} (sub : A ⊆ W) (many : A.card ≤ 3) (ne : A.Nonempty) :
    A ∈ (W ×ˢ W ×ˢ W).image (fun x => ({x.1,x.2.1,x.2.2} : Finset ℕ)) := by
  obtain ⟨t,ht⟩ := ne
  have u (p) (hp : p ∈ A.erase t) := sub (mem_of_mem_erase hp)
  have e : insert t (A.erase t) = A := insert_erase ht
  have size := card_erase_add_one ht
  rcases (A.erase t).eq_empty_or_nonempty with empty|pos
  · exact mem_image.mpr ⟨(t,t,t),mem_product.mpr ⟨sub ht,mem_product.mpr ⟨sub ht,sub ht⟩⟩,
      by simpa [empty] using e⟩
  have := card_pos.mpr pos
  rcases (by omega : (A.erase t).card = 1 ∨ (A.erase t).card = 2) with one|two
  · obtain ⟨q,eq⟩ := card_eq_one.mp one
    have w := u q (by rw [eq];simp)
    exact mem_image.mpr ⟨(t,q,q),mem_product.mpr ⟨sub ht,mem_product.mpr ⟨w,w⟩⟩,
      by simpa [eq] using e⟩
  obtain ⟨q,r,_,eq⟩ := card_eq_two.mp two
  exact mem_image.mpr ⟨(t,q,r),mem_product.mpr ⟨sub ht,mem_product.mpr
    ⟨u q (by rw [eq];simp),u r (by rw [eq];simp)⟩⟩,by simpa [eq] using e⟩

lemma list_card (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    (lists P k R z H n).card ≤ R^9 := by
  let W := reports P (R^z) H n
  have size : W.card ≤ R^3 := reports_card s cap lo hi
  have sub : lists P k R z H n ⊆
      (W ×ˢ W ×ˢ W).image (fun x => ({x.1,x.2.1,x.2.2} : Finset ℕ)) := by
    intro A ha
    obtain ⟨p,h,hit⟩ := mem_filter.mp ha
    have a := mem_powerset.mp p
    apply encode (fun q hq => mem_filter.mpr ⟨a hq,hit q hq⟩) (late_size s h (pr.sub a))
    by_contra! e
    have u := h.1
    rw [e,rad,prod_empty] at u
    exact u.not_ge (Nat.one_le_pow _ _ s.pos)
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_product,card_product]
  exact (Nat.mul_le_mul size (Nat.mul_le_mul size size)).trans_eq (by ring)

end
end PairBound.Law
