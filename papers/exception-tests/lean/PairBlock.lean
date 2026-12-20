import ModCost
import PairWitness

/-! Convert pairs of large prime-square witnesses to points. The
shifts may be any two distinct nonnegative integers ≤ R. -/
namespace PairBound
open Finset

variable {L U n a b q r R X V k i j : ℕ}

def Block (k R n : ℕ) := R^(30*k-1) < n ∧ n ≤ R^(30*k)

lemma floor_block (rp : 2 ≤ R) (kp : 2 ≤ k) (h : Block k R n)
    (small : a ≤ R) : a < n ∧ R^(30*k) ≤ R^2*(n-a) := by
  have z : R ≤ R^(30*k-2) := Nat.le_self_pow (by omega : 30*k-2 ≠ 0) _
  have m : 2*R^(30*k-2) ≤ R^(30*k-1) := by
    apply (Nat.mul_le_mul_right _ rp).trans
    rw [← pow_succ',show 30*k-2+1=30*k-1 by omega]
  have t := h.1
  have bound : R^(30*k-2) ≤ n-a := by omega
  refine ⟨by omega,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left _ bound)
  rw [← pow_add,show 2+(30*k-2)=30*k by omega]

lemma height_ok (hi : i ≤ 12*k) :
    R^(30*k) ≤ (R^i)^2 * R^(30*k-2*i) := by
  rw [← pow_mul,← pow_add,show i*2+(30*k-2*i)=30*k by omega]

lemma point_box (u : Witness L U n a q) (v : Witness L U n b r)
    (an : a < n) (bn : b < n) (ar : a ≤ R) (br : b ≤ R)
    (hn : n ≤ X) (le : X ≤ L^2*V) (bound : U ≤ R*L)
    (high : X ≤ R^2*(n-a)) : Box R X U V (pt n a b q r) := by
  obtain ⟨ap,al⟩ := u.cofactor an hn le
  obtain ⟨bp,bl⟩ := v.cofactor bn hn le
  have rq := v.small.trans (bound.trans (Nat.mul_le_mul_left R u.large.le))
  have qr := u.small.trans (bound.trans (Nat.mul_le_mul_left R v.large.le))
  have size : (X:ℤ) ≤ (R:ℤ)^2*((q:ℤ)^2*↑((n-a)/q^2:ℕ)) := by
    rw [int_factor u an,← Nat.cast_sub an.le]
    exact_mod_cast high
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,size,?_⟩
  · exact Int.ofNat_lt.mpr u.prime.pos
  · exact Int.ofNat_lt.mpr v.prime.pos
  · exact Int.ofNat_lt.mpr bp
  · exact Int.ofNat_lt.mpr ap
  · exact Int.ofNat_le.mpr u.small
  · exact Int.ofNat_le.mpr v.small
  · exact Int.ofNat_le.mpr bl
  · exact Int.ofNat_le.mpr al
  · change (r:ℤ) ≤ (R:ℤ)*q
    exact_mod_cast rq
  · change (q:ℤ) ≤ (R:ℤ)*r
    exact_mod_cast qr
  rw [point_equation u v an bn,abs_le]
  omega

theorem large_pair {S : Finset ℕ}
    (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k)
    (ar : a ≤ R) (br : b ≤ R) (ab : a ≠ b)
    (blk : ∀ n ∈ S, Block k R n)
    (obs : ∀ n ∈ S, twin (R^i) (R^(i+1)) a b n) :
    S.card ≤ R^(18*k+18) := by
  classical
  unfold twin at obs
  choose! q r first second using obs
  let P := fun n => pt n a b (q n) (r n)
  have big := s.large
  have rp : 2 ≤ R := by omega
  have low : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) R
  have sz : R^(30*k) < (R^i)^4 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have inj : simple P S := by
    intro n hn m hm e
    have diff := pair_diff (first n hn) (second n hn) ab (ar.trans low) (br.trans low)
    change (q n:ℤ)*r m = (q m:ℤ)*r n at e
    exact pair_unique (first n hn) (second n hn) (first m hm) (second m hm)
      diff (by exact_mod_cast e) sz (blk n hn).2 (blk m hm).2
  have b₁ (n : ℕ) (hn : n ∈ S) := floor_block rp kp (blk n hn) ar
  have b₂ (n : ℕ) (hn : n ∈ S) := floor_block rp kp (blk n hn) br
  refine Modular.uniform (p:=P) (h:=(b:ℤ)-a) s kp lo hi
    (fun n hn => point_box (first n hn) (second n hn) (b₁ n hn).1 (b₂ n hn).1 ar br
      (blk n hn).2 (height_ok hi) (by rw [pow_succ']) (b₁ n hn).2)
    inj (by omega) (by omega)
    (fun n hn => point_equation (first n hn) (second n hn) (b₁ n hn).1 (b₂ n hn).1) ?_ ?_
  · intro n hn
    have diff := pair_diff (first n hn) (second n hn) ab (ar.trans low) (br.trans low)
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [P,pt] using (first n hn).prime
    · simpa [P,pt] using (second n hn).prime
    · simpa [P,pt] using diff
    · simpa [P,pt] using (first n hn).large
    · simpa [P,pt] using (second n hn).large
  intro n hn m hm ue se
  have fn : (P n).u^2*(P n).s = (n:ℤ)-a := int_factor (first n hn) (b₁ n hn).1
  have fm : (P m).u^2*(P m).s = (m:ℤ)-a := int_factor (first m hm) (b₁ m hm).1
  rw [ue,se,fm] at fn
  omega

end PairBound
