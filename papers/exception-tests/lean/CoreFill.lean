import CorePrune

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Branch Early
open scoped Classical Topology
noncomputable section
variable {s t v : Finset ℕ} {n L q y : ℕ} {δ : ℝ}

lemma thin (s : Finset ℕ) (L n : ℕ) :
    ∃ t ⊆ s, t.card ≤ L ∧ Envelope.count t n L ≤ Envelope.count s n L := by
  let F := (range L).filter (fun i => Blocks s n (1+i))
  have each (i : ℕ) (hi : i ∈ F) : ∃ p ∈ s, Hit p n (1+i) := (mem_filter.mp hi).2
  choose! f hf wf using each
  let t := F.image f
  refine ⟨t,image_subset_iff.mpr hf,card_image_le.trans ((card_filter_le ..).trans_eq (card_range L)),
    card_le_card ?_⟩
  intro i hi
  obtain ⟨lt,no⟩ := Envelope.left_mem.mp hi
  refine Envelope.left_mem.mpr ⟨lt,fun q hq h => ?_⟩
  have v : i ∈ F := mem_filter.mpr ⟨mem_range.mpr lt,q,hq,h⟩
  exact no _ (mem_image_of_mem f v) (wf i v)

theorem fill (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ s : Finset ℕ, Envelope.Good s → ∀ n, value L ≤ (1+δ)*quote L n s := by
  filter_upwards [enough (by norm_num : (0:ℝ)<5) dp,eventually_ge_atTop 3] with L en lp
  intro s hs n
  obtain ⟨t,sub,small,cnt⟩ := thin s L n
  have ht : Envelope.Good t := fun _ h => hs _ (sub h)
  obtain ⟨B,lb,cost,sz⟩ := en
  let V := B.primesLE \ (t ∪ range 3)
  have many : (vacancies L n t).card ≤ V.card := by
    refine (Envelope.count_le t n L).trans ?_
    have a : B.primesLE.card ≤ V.card + (t ∪ range 3).card := card_le_card_sdiff_add_card
    have b := card_union_le t (range 3)
    rw [Nat.primesLE_card_eq_primeCounting] at a
    rw [card_range] at b
    have ll : 5*L ≤ B.primeCounting := by exact_mod_cast sz
    omega
  obtain ⟨u,su,cu⟩ := exists_subset_card_eq many
  have hu : Envelope.Good u := by
    intro q hq
    obtain ⟨p,b⟩ := mem_sdiff.mp (su hq)
    exact ⟨(Nat.mem_primesLE.mp p).2,le_of_not_gt
      (fun v => b (mem_union_right _ (mem_range.mpr v)))⟩
  have dis : Disjoint t u := disjoint_left.mpr fun q a b => (mem_sdiff.mp (su b)).2 (mem_union_left _ a)
  obtain ⟨m,hm,_⟩ := realize ht hu dis (bijection cu)
  have cv : covers L (t ∪ u) := ⟨combine ht hu,m,(mem_filter.mp hm).2.2⟩
  have pp := Price.pos L
  have a := log_le_log (by positivity : (0:ℝ)<least L) (Nat.cast_le.mpr (bound cv))
  rw [bills cv.1,bill,sum_union dis] at a
  have b : bill u ≤ (Envelope.count s n L:ℝ)*((1+δ)*log L) := by
    calc
      _ ≤ ∑ _q ∈ u, ((1+δ)*log L) := by
        apply sum_le_sum
        intro q hq
        have pos := (hu q hq).1.pos
        exact (log_le_log (by positivity)
          (Nat.cast_le.mpr (Nat.mem_primesLE.mp (mem_sdiff.mp (su hq)).1).1)).trans cost
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,cu]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt)
          (mul_nonneg (by positivity) (log_natCast_nonneg _))
  have d : bill t ≤ bill s := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => log_natCast_nonneg _)
  change log (least L) ≤ bill t + bill u at a
  unfold value quote
  linarith only [a,b,d,mul_nonneg dp.le (bill_pos s)]

end
end ShiftGap.Price.Shortlist
