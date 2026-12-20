import LawRunRate

/-! Arbitrary shifts anywhere below the interval. At these scales each late set has exactly two primes. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

structure Grid (T Y R : ℕ) : Prop where
  tp : 0 < T
  gap : 3*T ≤ 2*Y
  rp : 100 ≤ R
  cap : T+1 ≤ R
  tau : tauCap (R^(Y+T)) R

lemma Grid.one (s : Grid T Y R) : 1 ≤ R := le_trans (by decide) s.rp

structure Line (T Y R n a q : ℕ) : Prop extends Witness (R^(Y-T)) (R^T) n a q where
  lt : a < n

structure Joint (T Y R n a b q r : ℕ) : Prop where
  left : Line T Y R n a q
  right : Line T Y R n b r
  ne : q ≠ r
  big : R^Y < q*r

lemma Joint.height (s : Grid T Y R) (h : Joint T Y R n a b q r) :
    R^(Y+T) < q^2*r^2 := by
  rw [← mul_pow]
  have := s.gap
  exact (Nat.pow_le_pow_right s.one (show Y+T ≤ Y*2 by omega)).trans_lt
    (by rw [pow_mul]; exact Nat.pow_lt_pow_left h.big (by decide))

lemma Joint.distinct (s : Grid T Y R) (h : Joint T Y R n a b q r) (hi : n ≤ R^(Y+T)) :
    a ≠ b := by
  rintro rfl
  have d := (((Nat.coprime_primes h.left.prime h.right.prime).mpr h.ne).pow 2 2).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' h.left.lt.le).mp h.left.hit)
    ((Nat.modEq_iff_dvd' h.right.lt.le).mp h.right.hit)
  exact (hi.trans_lt (h.height s)).not_ge
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt h.left.lt) d).trans (Nat.sub_le ..))

lemma Joint.same (s : Grid T Y R) (h : Joint T Y R n a b q r) (g : Joint T Y R n' a b q r)
    (hi : n ≤ R^(Y+T)) (hu : n' ≤ R^(Y+T)) : n = n' :=
  (pair_mod h.left.toWitness h.right.toWitness g.left.toWitness g.right.toWitness h.ne).eq_of_lt_of_lt
    (hi.trans_lt (h.height s)) (hu.trans_lt (h.height s))

lemma lower (s : Grid T Y R) (h : late (R^T) (R^Y) A) (p : ℕ) (hp : p ∈ A) :
    R^(Y-T) < p := by
  have := s.gap
  by_contra! small
  have u := Nat.mul_le_mul small (h.2 p hp)
  simp only [rad,mul_prod_erase _ (fun x => x) hp,← pow_add,Nat.sub_add_cancel (show T ≤ Y by omega)] at u
  exact h.1.not_ge u

lemma small (s : Grid T Y R) (h : late (R^T) (R^Y) A) (pr : Primes A) :
    A.card ≤ 2 := by
  by_contra! many
  obtain ⟨q,hq,r,hr,p,hp,qr,qp,rp⟩ := two_lt_card.mp many
  have sub : ({q,r} : Finset ℕ) ⊆ A.erase p := by
    simp [insert_subset_iff,qp,rp,hq,hr]
  have e := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x : ℕ => x) sub
    (fun x hx _ => (pr x (mem_of_mem_erase hx)).pos)
  rw [prod_insert (by simp [qr]),prod_singleton] at e
  have y := s.gap
  have big := Nat.mul_lt_mul_of_lt_of_lt (lower s h q hq) (lower s h r hr)
  rw [← pow_add] at big
  exact big.not_ge ((e.trans (h.2 p hp)).trans (Nat.pow_le_pow_right s.one (by omega)))

def found (T Y R n : ℕ) (H : Finset ℕ) :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ q r, q ≤ r ∧ Joint T Y R n a b q r

theorem locate (s : Grid T Y R) (h : late (R^T) (R^Y) A) (pr : Primes A)
    (hit : present 2 (mask 1 H) A n) (lo : ∀ a ∈ H, a < n) (hi : n ≤ R^(Y+T)) :
    found T Y R n H := by
  have make (p) (hp : p ∈ A) : ∃ a ∈ H, a < n ∧ a ≡ n [MOD p^2] := by
    obtain ⟨a,ha,e⟩ := mem_image.mp (hit p hp)
    exact ⟨a,ha,lo a ha,by rw [one_mul] at e;exact e⟩
  have e : A.Nonempty := by
    by_contra! empty
    have v := h.1
    rw [empty,rad,prod_empty] at v
    exact v.not_ge (Nat.one_le_pow _ _ s.one)
  have eq : A.card = 2 := by
    have pos := card_pos.mpr e
    have cap := small s h pr
    by_contra bad
    obtain ⟨q,eq⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have g := h.1
    rw [eq,rad,prod_singleton] at g
    have v := s.gap
    have x : R^(Y+T) < q^2 :=
      (Nat.pow_le_pow_right s.one (show Y+T ≤ Y*2 by omega)).trans_lt
        (by rw [pow_mul]; exact Nat.pow_lt_pow_left g (by decide))
    obtain ⟨a,_,an,hn⟩ := make q (by simp [eq])
    exact (hi.trans_lt x).not_ge
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt an) ((Nat.modEq_iff_dvd' an.le).mp hn)).trans (Nat.sub_le ..))
  obtain ⟨q,r,ne,eq⟩ := card_eq_two.mp eq
  have hq : q ∈ A := by simp [eq]
  have hr : r ∈ A := by simp [eq]
  have ql : q ≤ R^T := by simpa [eq,rad,erase_insert_of_ne ne] using h.2 r hr
  have rl : r ≤ R^T := by simpa [eq,rad,ne] using h.2 q hq
  obtain ⟨a,ha,an,hn⟩ := make q hq
  obtain ⟨b,hb,bn,hm⟩ := make r hr
  have left : Line T Y R n a q := ⟨⟨pr q hq,lower s h q hq,ql,hn⟩,an⟩
  have right : Line T Y R n b r := ⟨⟨pr r hr,lower s h r hr,rl,hm⟩,bn⟩
  have size : R^Y < q*r := by simpa [eq,rad,ne] using h.1
  rcases le_total q r with u|u
  · exact ⟨a,ha,b,hb,q,r,u,left,right,ne,size⟩
  exact ⟨b,hb,a,ha,r,q,u,right,left,ne.symm,by rwa [mul_comm]⟩

end
end PairBound.Law.Far
