import PairBlock

/-! Smaller prime ranges require only a CRT bound. Unit steps in
the exponent avoid summing any reciprocal prime weights. -/
namespace PairBound
open Finset

variable {L U a b R k T : ℕ} {S : Finset ℕ}

theorem cheap_pair_when
    (sep : ∀ {n q r}, Witness L U n a q → Witness L U n b r → q ≠ r)
    (size : ∀ n ∈ S, n ≤ L^4*T) (obs : ∀ n ∈ S, twin L U a b n) :
    S.card ≤ (U*U)*(T+1) := by
  classical
  unfold twin at obs
  choose! q r first second using obs
  let M (n : ℕ) := q n^2*r n^2
  have sub : S.card ≤ #((Icc 1 U ×ˢ Icc 1 U) ×ˢ range (T+1)) := by
    apply card_le_card_of_injOn (fun n => ((q n,r n),n/M n))
    · intro n hn
      have u := first n hn
      have v := second n hn
      have low : L^4 ≤ M n := by
        rw [show L^4 = L^2*L^2 by ring]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left u.large.le 2) (Nat.pow_le_pow_left v.large.le 2)
      have qp := u.prime.pos
      have rp := v.prime.pos
      have mp : 0 < M n := by unfold M; positivity
      have hi := (size n hn).trans (Nat.mul_le_mul_right T low)
      have lim : n/M n ≤ T :=
        (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel_left T mp)
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨qp,u.small⟩,
        mem_Icc.mpr ⟨rp,v.small⟩⟩,mem_range.mpr (Nat.lt_succ_of_le lim)⟩
    intro n hn m hm eq
    have qs : q n = q m := congrArg (fun x => x.1.1) eq
    have rs : r n = r m := congrArg (fun x => x.1.2) eq
    have lim : n/M n = m/M m := congrArg Prod.snd eq
    have same : M n = M m := by unfold M;rw [qs,rs]
    have diff := sep (first n hn) (second n hn)
    have md : n % M n = m % M n :=
      pair_mod (first n hn) (second n hn) (qs.symm ▸ first m hm)
        (rs.symm ▸ second m hm) diff
    calc
      n = n%M n + M n*(n/M n) := (Nat.mod_add_div ..).symm
      _ = m%M m + M m*(m/M m) := by rw [md,lim,same]
      _ = m := Nat.mod_add_div ..
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] using sub

theorem cheap_pair (al : a ≤ L) (bl : b ≤ L) (ab : a ≠ b)
    (size : ∀ n ∈ S, n ≤ L^4*T) (obs : ∀ n ∈ S, twin L U a b n) :
    S.card ≤ (U*U)*(T+1) := by
  exact cheap_pair_when (fun u v => pair_diff u v ab al bl) size obs

lemma low_pair {i : ℕ} (rp : 2 ≤ R) (kp : 2 ≤ k) (lo : 6*k ≤ i) (hi : i ≤ 9*k)
    (ar : a ≤ R) (br : b ≤ R) (ab : a ≠ b)
    (blk : ∀ n ∈ S, Block k R n)
    (obs : ∀ n ∈ S, twin (R^i) (R^(i+1)) a b n) :
    S.card ≤ R^(18*k+18) := by
  have l : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  have pos : 0 < R := by omega
  have top (n : ℕ) (hn : n ∈ S) : n ≤ (R^i)^4*R^(30*k-4*i) := by
    rw [← pow_mul,← pow_add]
    exact (blk n hn).2.trans (Nat.pow_le_pow_right pos (by omega))
  have up : R^(30*k-4*i)+1 ≤ R^(30*k-4*i+1) := by
    rw [pow_succ]
    nlinarith [show 0 < R^(30*k-4*i) by positivity]
  apply (cheap_pair (ar.trans l) (br.trans l) ab top obs).trans
  apply (Nat.mul_le_mul_left _ up).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

end PairBound
