import PeriodicSample

/-! The density for a fixed-length list of early failures exists. It is a
supremum of exactly specified finite period counts with a tail bound. -/
namespace ShiftGap.Early
open Finset Real Branch Filter
open scoped Classical Topology
noncomputable section

def actual (L n : ℕ) := Odd n ∧ BadBlock 1 L n
def pool (B : ℕ) := (range (B+1)).filter Allowed

lemma pool_good (B : ℕ) : Envelope.Good (pool B) := fun _ h => (mem_filter.mp h).2

lemma forces {L n : ℕ} {s : Finset ℕ} (hs : Envelope.Good s)
    (h : thru L s n) (legal : 2^L < n) : actual L n := by
  refine ⟨h.1,fun i hi => ?_⟩
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 1+i ≤ L)) legal
  obtain ⟨q,hq,hit⟩ := h.2 i hi
  have div := (Nat.modEq_iff_dvd' lt.le).mp hit
  rw [pow_two] at div
  exact ⟨lt,fun sf => Nat.squarefree_iff_prime_squarefree.mp sf q (hs q hq).1 div⟩

lemma lower_actual {s : Finset ℕ} (hs : Envelope.Good s) (L X : ℕ) :
    freq X (thru L s) - 2^L/(X:ℝ) ≤ freq X (actual L) := by
  let I := (Ioc 0 X).filter (thru L s)
  let A := (Ioc 0 X).filter (actual L)
  have sub : I ⊆ A ∪ Ioc 0 (2^L) := by
    intro n hn
    obtain ⟨rng,h⟩ := mem_filter.mp hn
    rcases le_or_gt n (2^L) with le|gt
    · exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨(mem_Ioc.mp rng).1,le⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨rng,forces hs h gt⟩))
  have card : I.card ≤ A.card + 2^L := by
    simpa using (card_le_card sub).trans (card_union_le ..)
  rw [sub_le_iff_le_add,freq,freq,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  exact_mod_cast card

lemma upper_actual (L : ℕ) {X B : ℕ} (hx : 0 < X) (hb : 0 < B) :
    freq X (actual L) ≤ freq X (thru L (pool B)) + (L:ℝ)/B := by
  let A := (Ioc 0 X).filter (actual L)
  let F := thru L (pool B)
  let S := A.filter F
  let E := A.filter (fun n => ¬ F n)
  have c : A.card = S.card + E.card := (card_filter_add_card_filter_not ..).symm
  have sub : S ⊆ (Ioc 0 X).filter F := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have ok (n : ℕ) (h : n ∈ E) : n ≤ X ∧ Odd n ∧ BadBlock 1 L n :=
    let a := mem_filter.mp (mem_filter.mp h).1
    ⟨(mem_Ioc.mp a.1).2,a.2⟩
  have bound : (E.card:ℝ) ≤ X*((L:ℝ)/B) := by
    apply largePart (by decide : 0 < (1:ℕ)) hb (fun n h => (ok n h).1)
      (fun n h => (ok n h).2.1) (fun n h => (ok n h).2.2)
    intro n hn small
    apply (mem_filter.mp hn).2
    refine ⟨(ok n hn).2.1,fun i hi => ?_⟩
    obtain ⟨q,b,pr,hit⟩ := small i hi
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩,hit⟩
  change A.card / (X:ℝ) ≤ count X F / (X:ℝ) + _
  rw [c,Nat.cast_add,add_div]
  exact add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (Nat.cast_nonneg X))
    ((div_le_iff₀ (by positivity)).mpr (bound.trans_eq (mul_comm ..)))

theorem density (L : ℕ) : Tendsto (fun X => freq X (actual L)) atTop (𝓝 (α L)) := by
  apply tendsto_order.mpr
  constructor
  · intro b low
    obtain ⟨_,⟨s,hs,rfl⟩,lt⟩ := exists_lt_of_lt_csSup (some_rate L) low
    have ht := (tendsto_period (thru_period L s) (D_pos hs)).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop ((2:ℝ)^L))
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds lt)] with X h
    exact lt_of_lt_of_le h (lower_actual hs L X)
  intro b high
  obtain ⟨B,bd⟩ := exists_nat_gt ((L:ℝ)/(b-α L))
  have diff := sub_pos.mpr high
  have bp : 0 < (B:ℝ) := (by positivity : 0 ≤ (L:ℝ)/(b-α L)).trans_lt bd
  have hB : 0 < B := by exact_mod_cast bp
  have los : (L:ℝ)/B < b-α L := by
    rw [div_lt_iff₀ diff] at bd
    rw [div_lt_iff₀ bp,mul_comm]
    exact bd
  have good := pool_good B
  have lim : exactRate L (pool B) + (L:ℝ)/B < b := by linarith [rate_le L good]
  have ht := (tendsto_period (thru_period L (pool B)) (D_pos good)).add
    (tendsto_const_nhds (x:=(L:ℝ)/B))
  filter_upwards [ht.eventually (gt_mem_nhds lim),eventually_gt_atTop 0] with X h hx
  exact lt_of_le_of_lt (upper_actual L hx hB) h

theorem enclosure (L : ℕ) {B : ℕ} (hb : 0 < B) :
    exactRate L (pool B) ≤ α L ∧ α L ≤ exactRate L (pool B) + (L:ℝ)/B := by
  refine ⟨rate_le L (pool_good B),?_⟩
  apply le_of_tendsto_of_tendsto (density L)
    ((tendsto_period (thru_period L (pool B)) (D_pos (pool_good B))).add
      (tendsto_const_nhds (x:=(L:ℝ)/B)))
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact upper_actual L hx hb

end
end ShiftGap.Early
