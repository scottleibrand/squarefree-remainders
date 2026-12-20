import ShiftTriple
import TripleCluster

/-! A fixed positive quota of missed shifts forces three witnesses
in one size range, unless a very large square already intervenes. -/
namespace PairBound.Triple.Scaled
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l z : ℕ}
open ShiftGap

noncomputable def danger (k R z n : ℕ) :=
  (Icc 0 R).filter (fun a => R^z*a < n ∧ ∃ q, q.Prime ∧ R^(137*k) < q ∧ R^z*a ≡ n [MOD q^2])

def huge (k R z n : ℕ) : Prop := ∃ a ≤ R, R^z*a < n ∧ ∃ q > R^(286*k), q^2 ∣ n-R^z*a

def matchKey (R z n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
  w.2.1 ≠ w.2.2.1 ∧ w.2.2.1 ≠ w.2.2.2 ∧ w.2.1 ≠ w.2.2.2 ∧
    R^z*w.2.1 < n ∧ R^z*w.2.2.1 < n ∧ R^z*w.2.2.2 < n ∧
    triple (R^w.1) (R^(w.1+1)) (R^z*w.2.1) (R^z*w.2.2.1) (R^z*w.2.2.2) n

lemma assigned (rp : 2 ≤ R) (no : ¬ huge k R z n)
    (ma : a ∈ danger k R z n) :
    ∃ i ∈ Ico (137*k) (286*k), ∃ q, a ≤ R ∧ R^z*a < n ∧ Witness (R^i) (R^(i+1)) n (R^z*a) q := by
  obtain ⟨ha,an,q,pr,low,hit⟩ := mem_filter.mp ma
  have ar := (mem_Icc.mp ha).2
  have high : q ≤ R^(286*k) := by
    by_contra! lt
    exact no ⟨a,ar,an,q,lt,(Nat.modEq_iff_dvd' an.le).mp hit⟩
  let i := Nat.log R (q-1)
  have p : q-1 ≠ 0 := by have := pr.two_le;omega
  have x : 137*k ≤ i := Nat.le_log_of_pow_le rp (by omega)
  have y : i < 286*k := Nat.log_lt_of_lt_pow p (by omega)
  have f : R^i ≤ q-1 := Nat.pow_log_le_self R p
  have g : q-1 < R^(i+1) := Nat.lt_pow_succ_log_self rp _
  exact ⟨i,mem_Ico.mpr ⟨x,y⟩,q,ar,an,pr,by omega,by omega,hit⟩

theorem cluster (rp : 2 ≤ R) (no : ¬ huge k R z n)
    (many : 298*k < (danger k R z n).card) :
    ∃ w ∈ keys k R, matchKey R z n w := by
  have hh (a) (h : a ∈ danger k R z n) := assigned rp no h
  choose! f mem out using hh
  let A := danger k R z n
  have some : ∃ i ∈ Ico (137*k) (286*k), 2 < (A.filter fun a => f a = i).card := by
    by_contra! bad
    have d := card_le_mul_card_image_of_maps_to mem 2 bad
    rw [Nat.card_Ico] at d
    omega
  obtain ⟨i,hi,m⟩ := some
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp m
  have w (a) (h : a ∈ A.filter fun a => f a = i) :
      ∃ q, a ≤ R ∧ R^z*a < n ∧ Witness (R^i) (R^(i+1)) n (R^z*a) q := by
    obtain ⟨t,g⟩ := mem_filter.mp h
    rw [← g];exact out a t
  obtain ⟨q,ar,an,u⟩ := w _ ha
  obtain ⟨r,br,bn,v⟩ := w _ hb
  obtain ⟨t,cr,cn,o⟩ := w _ hc
  exact ⟨(i,a,b,c),mem_product.mpr ⟨hi,mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ar⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,br⟩,mem_Icc.mpr ⟨Nat.zero_le _,cr⟩⟩⟩⟩,
    ab,bc,ac,an,bn,cn,q,r,t,u,v,o⟩

end PairBound.Triple.Scaled
