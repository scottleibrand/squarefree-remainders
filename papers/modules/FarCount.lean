import FarBand

/-! Sum over the two size parameters and then the shifts. No hypothesis on their differences. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma pair (s : Grid T Y R) (meth : Method T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    (obs : ∀ n ∈ S, ∃ q r, q ≤ r ∧ Joint T Y R n a b q r) :
    S.card ≤ R^(Y+9) := by
  choose! x y order hit using obs
  let P := fun n => (x n:ℤ) ∣ (a:ℤ)-b
  have e : S.card = (S.filter P).card + (S.filter fun n => ¬P n).card :=
    (card_filter_add_card_filter_not ..).symm
  have d : (S.filter P).card ≤ R^(T+1) := bad s (fun n hn => sz n (mem_filter.mp hn).1)
    (x:=x) (y:=y) (a:=a) (b:=b) (fun n hn => hit n (mem_filter.mp hn).1)
    (fun _ h => (mem_filter.mp h).2)
  let W := S.filter fun n => ¬P n
  have sub : W ⊆ S := filter_subset ..
  have g : W.card ≤ R^(Y+8) := by
    let cond (n : ℕ) (p : ℕ × ℕ) := Zone T Y R p.1 p.2 (x n) (y n)
    apply (select (range (T+1) ×ˢ range (T+1)) cond (R^(Y+6)) _ _).trans
    · rw [card_product,card_range,← sq]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.cap 2)).trans_eq
        (by rw [← pow_add,show Y+6+2=Y+8 by omega])
    · intro n hn
      have v := levels s (hit n (sub hn)) (order n (sub hn))
      exact ⟨(_, _),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (v.mid.trans v.hi)),
        mem_range.mpr (Nat.lt_succ_of_le v.hi)⟩,v⟩
    intro p _ V vw t
    exact band s meth (fun n hn => sz n (sub (vw hn))) (fun n hn => hit n (sub (vw hn)))
      (fun _ hn => (mem_filter.mp (vw hn)).2) (i:=p.2) (m:=p.1) t
  rw [e,pow_succ' R (Y+8)]
  have := s.gap
  have rp := s.rp
  have sm := Nat.pow_le_pow_right s.one (show T+1 ≤ Y+8 by omega)
  exact (Nat.add_le_add (d.trans sm) g).trans
    (by rw [← two_mul];exact Nat.mul_le_mul_right _ (by omega))

lemma all (s : Grid T Y R) (meth : Method T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    (obs : ∀ n ∈ S, found T Y R n H) (hs : H.card ≤ R) :
    S.card ≤ R^(Y+11) := by
  let cond (n : ℕ) (p : ℕ × ℕ) := ∃ q r, q ≤ r ∧ Joint T Y R n p.1 p.2 q r
  apply (select (H ×ˢ H) cond (R^(Y+9)) _ _).trans
  · rw [card_product,← sq]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans_eq
      (by rw [← pow_add,show Y+9+2=Y+11 by omega])
  · intro n hn
    obtain ⟨a,ha,b,hb,h⟩ := obs n hn
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h⟩
  intro p _ V vs t
  exact pair s meth (fun n hn => sz n (vs hn)) (a:=p.1) (b:=p.2) t

end
end PairBound.Law.Far
