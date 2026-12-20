import LinkRotate

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

lemma decompose (pr : Primes P) (big : high P) (h : clear E) (L : ℕ) :
    18 * ideal 2 (B L) (both P) (after (score (L+6)) E) =
      ∑ u ∈ range 9, ideal 2 (B L) P (after (slice u L) E) := by
  induction P using induction_on_max generalizing E with
  | empty =>
    have v := lowpr pr
    simp only [both,empty_union] at v ⊢
    unfold B
    rw [full (p:=3) (P:={2}) Nat.prime_three
      ((mask_valid 1 (cuts (L+6)) v).2 _ (mem_insert_self ..)) (by simp)]
    simp_rw [joined,ideal_zero,after,union_empty]
    rw [show (3:ℕ)^2 = 9 by decide,← mul_div_assoc,div_eq_iff (by norm_num),
      Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [odd_base (clean h (by decide : 2 < 3) _ t)]
    have eq : (∀ j < L+6, shown (draw (mask 1 (cuts (L+6))) 3 t E) (2^(1+j))) ↔
        ready t L E := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [drawn (pow_cut hj) (show t<3^2 from mem_range.mp ht),and_iff_right (by decide : 2<3)]
      rfl
    simp only [slice,eq]
    ring
  | insert p P top ih =>
    have pp := pr p (mem_insert_self ..)
    have hp := big p (mem_insert_self ..)
    have sub := pr.sub (subset_insert ..)
    have bg : high P := fun q h => big q (mem_insert_of_mem h)
    have h' : ∀ q ∈ both P, q < p := by
      intro q hq
      simp only [both,mem_union,mem_insert,mem_singleton] at hq
      rcases hq with a|rfl|rfl
      · exact top _ a
      all_goals omega
    have eq : both (insert p P) = insert p (both P) := by ext; simp only [both,mem_union,mem_insert];tauto
    have v := lowpr pr
    rw [eq] at v ⊢
    unfold B
    rw [full pp ((mask_valid 1 (cuts (L+6)) v).2 _ (mem_insert_self ..)) h']
    simp_rw [full pp ((mask_valid 1 (cuts (L+6)) pr).2 _ (mem_insert_self ..)) top,joined]
    rw [← mul_div_assoc,← sum_div,Finset.mul_sum,sum_comm (s:=range 9)]
    congr 1
    exact sum_congr rfl fun t _ => ih sub bg (clean h (by omega) _ t)

theorem comparison (hc : c.Coprime 36) (tp : 3 ≤ T) (L : ℕ) :
    forecast (L+6) T ≤ 36 * ideal 2 (A c L) (primes T) (pay c L) := by
  let P := (primes T).filter (fun p => 3 < p)
  have sub : P ⊆ primes T := filter_subset ..
  have pr := (primes_ok T).sub sub
  have big : high P := fun _ hp => (mem_filter.mp hp).2
  have e : primes T = both P := by
    ext p
    simp only [both,P,mem_union,mem_insert,mem_singleton,mem_filter]
    constructor
    · intro hp
      have h := (primes_ok T p hp).two_le
      by_cases g : 3 < p
      · exact .inl ⟨hp,g⟩
      exact .inr (by omega)
    rintro (⟨a,_⟩|rfl|rfl)
    · exact a
    · exact covers le_rfl 3 Nat.prime_three tp
    exact covers le_rfl 2 Nat.prime_two (by omega)
  have a (F : Test) : after F ∅ = F := by funext s;simp [after]
  have dec := decompose (E:=∅) pr big (by simp [clear]) L
  simp_rw [a] at dec
  have bound (u : ℕ) :
      ideal 2 (B L) P (slice u L) ≤ 72*ideal 2 (A c L) (both P) (pay c L) := by
    obtain ⟨i,hi,turn⟩ := Price.Fibre.turn hc u
    have ceil : ∀ p ∈ P, p ≤ T := by
      intro p hp
      have m := sub hp
      simp [primes] at m
      omega
    have g := lift (E:=∅) (D:=∅) (L:=L) hc hi turn
      (by simp [relates,shown]) pr big (by omega) ceil
    rw [a,a] at g
    have k : 1 ≤ K T := by unfold K; exact le_add_of_nonneg_right (by positivity)
    exact le_trans (le_mul_of_one_le_left (posIdeal (H:=cuts (L+6)) (F:=slice u L) pr
      (fun D => by unfold slice;split <;> norm_num)) k) g
  have y := sum_le_sum (s:=range 9) fun t _ => bound t
  rw [← dec,sum_const,card_range,nsmul_eq_mul] at y
  unfold forecast
  rw [e]
  unfold B at y
  norm_num at y
  linarith

end
end PairBound.Law.Link
