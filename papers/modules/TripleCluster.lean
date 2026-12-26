import TripleOuter
import PairBurst

/-! A fixed positive quota of missed shifts forces three witnesses
in one size range, unless a very large square already intervenes. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}
open ShiftGap

def huge (k R n : ℕ) : Prop := ∃ a ≤ R, a < n ∧ ∃ q > R^(286*k), q^2 ∣ n-a
def keys (k R : ℕ) :=
  Ico (137*k) (286*k) ×ˢ (Icc 0 R ×ˢ Icc 0 R ×ˢ Icc 0 R)
def matchKey (R n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
  w.2.1 ≠ w.2.2.1 ∧ w.2.2.1 ≠ w.2.2.2 ∧ w.2.1 ≠ w.2.2.2 ∧
    triple (R^w.1) (R^(w.1+1)) w.2.1 w.2.2.1 w.2.2.2 n

lemma assigned (rp : 2 ≤ R) (rn : R < n) (no : ¬ huge k R n) (e : 6*l = 137*k)
    (ma : a ∈ marked l R n) :
    ∃ i ∈ Ico (137*k) (286*k), ∃ q, a ≤ R ∧ Witness (R^i) (R^(i+1)) n a q := by
  obtain ⟨ha,q,pr,low,hit⟩ := mem_filter.mp ma
  have ar := (mem_Icc.mp ha).2
  have an := ar.trans_lt rn
  have high : q ≤ R^(286*k) := by
    by_contra! lt
    exact no ⟨a,ar,an,q,lt,(Nat.modEq_iff_dvd' an.le).mp hit⟩
  let i := Nat.log R (q-1)
  have p : q-1 ≠ 0 := by have := pr.two_le;omega
  rw [e] at low
  have x : 137*k ≤ i := Nat.le_log_of_pow_le rp (by omega)
  have y : i < 286*k := Nat.log_lt_of_lt_pow p (by omega)
  have f : R^i ≤ q-1 := Nat.pow_log_le_self R p
  have g : q-1 < R^(i+1) := Nat.lt_pow_succ_log_self rp _
  exact ⟨i,mem_Ico.mpr ⟨x,y⟩,q,ar,pr,by omega,by omega,hit⟩

theorem cluster (rp : 2 ≤ R) (rn : R < n) (no : ¬ huge k R n) (e : 6*l = 137*k)
    (many : 298*k < (marked l R n).card) :
    ∃ w ∈ keys k R, matchKey R n w := by
  have hh (a) (h : a ∈ marked l R n) := assigned rp rn no e h
  choose! f mem out using hh
  let A := marked l R n
  have some : ∃ i ∈ Ico (137*k) (286*k), 2 < (A.filter fun a => f a = i).card := by
    by_contra! bad
    have d := card_le_mul_card_image_of_maps_to mem 2 bad
    rw [Nat.card_Ico] at d
    omega
  obtain ⟨i,hi,m⟩ := some
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp m
  have w (a) (h : a ∈ A.filter fun a => f a = i) :
      ∃ q, a ≤ R ∧ Witness (R^i) (R^(i+1)) n a q := by
    obtain ⟨t,g⟩ := mem_filter.mp h
    rw [← g];exact out a t
  obtain ⟨q,ar,u⟩ := w _ ha
  obtain ⟨r,br,v⟩ := w _ hb
  obtain ⟨t,cr,o⟩ := w _ hc
  exact ⟨(i,a,b,c),mem_product.mpr ⟨hi,mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ar⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,br⟩,mem_Icc.mpr ⟨Nat.zero_le _,cr⟩⟩⟩⟩,
    ab,bc,ac,q,r,t,u,v,o⟩

lemma keys_bound (s : Deck k j R) : (keys k R).card ≤ R^7 := by
  obtain ⟨l,e,w⟩ := s.setup
  have hi := w.index_bound
  have big := s.big
  have t : R+1 ≤ R^2 := by nlinarith
  rw [keys,card_product,card_product,card_product,Nat.card_Ico,Nat.card_Icc,Nat.sub_zero]
  apply (Nat.mul_le_mul (by omega : 286*k-137*k ≤ R)
    (Nat.mul_le_mul t (Nat.mul_le_mul t t))).trans_eq
  ring

end PairBound.Triple
