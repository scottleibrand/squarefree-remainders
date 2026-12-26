import PairLow

/-! A local cluster estimate for arbitrary offsets, independent of the
choice of test positions in the sieve. -/
namespace PairBound
open Finset
open scoped Classical
noncomputable section

def ranges (k R : ℕ) : Finset (ℕ × ℕ) :=
  (Ico (6*k) (12*k)).image (fun i => (R^i,R^(i+1)))

def cluster (k R n : ℕ) : Prop :=
  ∃ w ∈ ranges k R, ∃ a ≤ R, ∃ b ≤ R, a ≠ b ∧ twin w.1 w.2 a b n

def affected (k R n a : ℕ) := ∃ q, Witness (R^(6*k)) (R^(12*k)) n a q

variable {R k j n a b q : ℕ} {S : Finset ℕ}

lemma ranges_card (k R : ℕ) : (ranges k R).card ≤ 6*k := by
  apply card_image_le.trans
  rw [Nat.card_Ico]
  omega

lemma locate (rp : 2 ≤ R) (u : affected k R n a) :
    ∃ w ∈ ranges k R, ∃ q, Witness w.1 w.2 n a q := by
  obtain ⟨q,hq⟩ := u
  have low := hq.large
  have hi := hq.small
  let i := Nat.log R (q-1)
  have p : q-1 ≠ 0 := by have := hq.prime.two_le;omega
  have l : 6*k ≤ i := Nat.le_log_of_pow_le rp (by omega)
  have t : i < 12*k := Nat.log_lt_of_lt_pow p (by omega)
  have f : R^i ≤ q-1 := Nat.pow_log_le_self R p
  have g : q-1 < R^(i+1) := Nat.lt_pow_succ_log_self rp _
  have mem : (R^i,R^(i+1)) ∈ ranges k R :=
    mem_image.mpr ⟨i,mem_Ico.mpr ⟨l,t⟩,rfl⟩
  exact ⟨_,mem,q,hq.prime,by change R^i < q;omega,by change q ≤ R^(i+1);omega,hq.hit⟩

lemma sparse_offsets (rp : 2 ≤ R) (clean : ¬cluster k R n) (A : Finset ℕ)
    (small : ∀ a ∈ A, a ≤ R) (all : ∀ a ∈ A, affected k R n a) :
    A.card ≤ 6*k := by
  have h (a : ℕ) (ha : a ∈ A) := locate rp (all a ha)
  choose! w mem witness using h
  apply le_trans _ (ranges_card k R)
  apply card_le_card_of_injOn w (fun a ha => mem a ha)
  intro a ha b hb eq
  by_contra ne
  obtain ⟨q,u⟩ := witness a ha
  obtain ⟨r,v⟩ := witness b hb
  rw [← eq] at v
  exact clean ⟨_,mem a ha,a,small a ha,b,small b hb,ne,q,r,u,v⟩

lemma any_band (s : Strong k j R) (kp : 2 ≤ k) {w : ℕ × ℕ}
    (rg : w ∈ ranges k R) (ar : a ≤ R) (br : b ≤ R) (ab : a ≠ b)
    (blk : ∀ n ∈ S, Block k R n) (obs : ∀ n ∈ S, twin w.1 w.2 a b n) :
    S.card ≤ R^(18*k+18) := by
  have rp := le_trans (by decide : 2 ≤ 128) s.large
  simp only [ranges,mem_image,mem_Ico] at rg
  obtain ⟨i,⟨l,t⟩,rfl⟩ := rg
  rcases le_total i (9*k) with low|high
  · exact low_pair rp kp l low ar br ab blk obs
  exact large_pair s kp high t.le ar br ab blk obs

lemma cluster_count (s : Strong k j R) (kp : 2 ≤ k)
    (blk : ∀ n ∈ S, Block k R n) (obs : ∀ n ∈ S, cluster k R n) :
    S.card ≤ R^(18*k+22) := by
  have h (n : ℕ) (hn : n ∈ S) :
      ∃ x ∈ ranges k R ×ˢ (Icc 0 R ×ˢ Icc 0 R),
        x.2.1 ≠ x.2.2 ∧ twin x.1.1 x.1.2 x.2.1 x.2.2 n := by
    obtain ⟨w,hw,a,ha,b,hb,ab,u⟩ := obs n hn
    exact ⟨(w,a,b),mem_product.mpr ⟨hw,mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ha⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,hb⟩⟩⟩,ab,u⟩
  choose! f mem neq hit using h
  apply (card_le_mul_card_image_of_maps_to mem (R^(18*k+18)) ?_).trans
  · rw [card_product,card_product,Nat.card_Icc,Nat.sub_zero]
    have t := s.big
    have e : j < R := s.power.symm ▸ Nat.lt_two_pow_self
    have u := s.large
    have w : (ranges k R).card ≤ R := (ranges_card ..).trans (by omega)
    have g : (R+1)*(R+1) ≤ R^3 := by
      apply le_trans (b:=(2*R)*(2*R))
      · exact Nat.mul_le_mul (by omega) (by omega)
      rw [show (2*R)*(2*R) = 4*R^2 by ring,pow_succ' R 2]
      exact Nat.mul_le_mul_right _ (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul w g)).trans
    rw [← pow_succ',← pow_add]
  intro x hx
  obtain ⟨hw,u⟩ := mem_product.mp hx
  obtain ⟨a,b⟩ := mem_product.mp u
  let T := S.filter (fun i => f i = x)
  rcases T.eq_empty_or_nonempty with empty|⟨n,hn⟩
  · change T.card ≤ _
    simp [empty]
  have ab := neq n (mem_filter.mp hn).1
  rw [(mem_filter.mp hn).2] at ab
  apply any_band s kp hw (mem_Icc.mp a).2 (mem_Icc.mp b).2 ab
    (fun i hi => blk i (mem_filter.mp hi).1)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact hit i (mem_filter.mp hi).1

end
end PairBound
