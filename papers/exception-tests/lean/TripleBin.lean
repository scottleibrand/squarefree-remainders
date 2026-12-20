import TripleWitness

/-! Fix the first two prime witnesses and partition the third.
One representative of the interval provides the common residue. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

structure Parameters (Q V X U W H R d : ℕ) : Prop where
  low : X < Q^6
  width : 0 < U
  lower : U ≤ Q
  high : X ≤ Q^2*W
  det : cost d U W < (Q^4)^d
  rp : 0 < R
  hp : 0 < H
  uh : U ≤ H
  wh : W ≤ H
  cp : cap (d+1) H R

lemma bin (f : Off Q a b c) (s : Parameters Q V X U W H R d)
    (size : ∀ n ∈ S, c < n ∧ n ≤ X) {w : ℕ → ℕ}
    (hit : ∀ n ∈ S, Hit Q V a b c n q r (w n))
    (same : ∀ n ∈ S, w n/U = l) : S.card ≤ bill (d+1) R := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let x (n) : ℤ := ↑(w n%U)
  let y (n) : ℤ := ↑((n-c)/(w n)^2:ℕ)
  let m : ℤ := ↑(U*l)
  have e (n) (hn : n ∈ S) : m+x n = w n := by
    unfold m x
    rw [← Int.natCast_add,← same n hn,add_comm,Nat.mod_add_div]
  have first := hit g hg
  let L := q^2*r^2
  have ge : Q^4 ≤ L := by
    rw [show Q^4 = Q^2*Q^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left first.first.large.le _)
      (Nat.pow_le_pow_left first.second.large.le _)
  have mod (n) (hn : n ∈ S) : (L:ℤ) ∣ (m+x n)^2*y n-(g-c:ℤ) := by
    have h := hit n hn
    rw [e n hn,show y n = ↑((n-c)/(w n)^2:ℕ) from rfl,int_factor h.third (size n hn).1,
      sub_sub_sub_cancel_right]
    exact Nat.modEq_iff_dvd.mp (pair_mod first.first first.second h.first h.second (first.qr f))
  apply inverse_square first.first.prime
    (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) (r^2)) (first.unit f)
    _ _ (s.lower.trans_lt first.first.large) _ mod (s.det.trans_le (Nat.pow_le_pow_left ge _))
    s.rp s.hp s.uh s.wh s.cp
  · intro n _
    simp only [x,Int.natAbs_natCast]
    exact ⟨by positivity,(Nat.mod_lt _ s.width).le⟩
  · intro n hn
    rw [show y n = ↑((n-c)/(w n)^2:ℕ) from rfl,Int.natAbs_natCast]
    exact ((hit n hn).third.cofactor (size n hn).1 (size n hn).2 s.high).2
  intro n hn n' hn' eq
  have wq : w n = w n' := by
    have a := e n hn
    rw [eq,e n' hn'] at a
    exact Int.ofNat_inj.mp a.symm
  have v := hit n hn
  rw [wq] at v
  exact v.unique (hit n' hn') f s.low (size n hn).2 (size n' hn').2

theorem three (f : Off Q a b c) (s : Parameters Q V X U W H R d)
    (size : ∀ n ∈ S, c < n ∧ n ≤ X) (hit : ∀ n ∈ S, triple Q V a b c n) :
    S.card ≤ bill (d+1) R * (V*(V*(V/U+1))) := by
  unfold triple at hit
  choose! p v w o using hit
  let key (n) := (p n,v n,w n/U)
  have maps (n) (hn : n ∈ S) : key n ∈ Icc 1 V ×ˢ Icc 1 V ×ˢ range (V/U+1) := by
    obtain ⟨x,y,z⟩ := o n hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨x.prime.pos,x.small⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨y.prime.pos,y.small⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right z.small))⟩⟩
  apply (card_le_mul_card_image_of_maps_to maps (bill (d+1) R) ?_).trans
  · rw [card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range]
  rintro ⟨q,r,l⟩ _
  apply bin (q:=q) (r:=r) (w:=w) (l:=l) f s (fun n hn => size n (mem_filter.mp hn).1)
  · intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    simp only [key,Prod.mk.injEq] at e
    rw [← e.1,← e.2.1]
    exact o n h
  exact fun _ h => congrArg (fun z => z.2.2) (mem_filter.mp h).2

end PairBound.Triple
