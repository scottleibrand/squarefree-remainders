import RepresentationLoad

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Apply the one-power exceptional estimate only to primes above B.
At a shifted input with low load, almost every final exponent passes. -/

def thinRow (B : ℕ) (δ : ℝ) (n : ℕ) :=
  Rankin.Full.Few (fun q => B < q) (cheap B δ) (1-4*δ) n

theorem row_count (dp : 0 < δ) (B : ℕ) (ep : 0 < ε) :
    globalCount (thinRow B δ) (423/709+ε) :=
  Rankin.Full.margin_count ep (by linarith : 1-4*δ < 1-3*δ)
    (local_margin (fun q => B < q) (3*δ))

def struck (B n i : ℕ) := ∃ q, Allowed q ∧ B < q ∧ Hit q n (1+i)
def hitsAbove (B L n : ℕ) := ∑ i ∈ range L, flag (struck B n i)

lemma trivial_hits (B L n : ℕ) : hitsAbove B L n ≤ (L:ℝ) := by
  apply le_trans (sum_le_sum (fun i _ => flag_le_one (struck B n i)))
  simp

lemma row_good (h : cheap B δ n) (ok : ¬thinRow B δ n)
    (dp : 0 < δ) (lo : L ≤ length n) (hi : length n ≤ 2*L) :
    hitsAbove B L n ≤ 8*δ*(L:ℝ) := by
  let U := (range L).filter (struck B n)
  let V := passes (fun q => B < q) (length n) n
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro i hu hv
    obtain ⟨_,q,pr,p,hit⟩ := mem_filter.mp hu
    exact (mem_filter.mp hv).2.2 q pr p hit
  have both : U ∪ V ⊆ range (length n) :=
    union_subset ((filter_subset ..).trans (range_mono lo)) (filter_subset ..)
  have bound := card_le_card both
  rw [card_union_of_disjoint dis,card_range] at bound
  have lb : (length n:ℝ)*(1-4*δ) < (V.card:ℝ) :=
    lt_of_not_ge fun le => ok ⟨h,le⟩
  have a : (U.card:ℝ) + V.card ≤ length n := by exact_mod_cast bound
  have b : (length n:ℝ) ≤ 2*L := by exact_mod_cast hi
  rw [hitsAbove,flag_sum,size]
  change (U.card:ℝ) ≤ _
  nlinarith

theorem row_bound (t : Tail r B δ) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (big : 2^(2*R) ≤ L) (le : n ≤ 2^(2*L))
    (lo : L ≤ length n) (hi : length n ≤ 2*L) :
    hitsAbove B L n ≤ (8*δ + weight B L n/δ + flag (thinRow B δ n)) * L := by
  have wn := weight_nn B L n
  have fn := nn (thinRow B δ n)
  have p : 0 ≤ weight B L n/δ := div_nonneg wn dp.le
  by_cases h : thinRow B δ n
  · rw [yes h]
    exact (trivial_hits ..).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  by_cases low : weight B L n ≤ δ
  · exact (row_good (fits t rp small big le low) h dp lo hi).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have high : 1 ≤ weight B L n/δ := (one_le_div dp).mpr (le_of_not_ge low)
  exact (trivial_hits ..).trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem total_weight (t : Tail r B δ) (many : r ≤ m)
    (legal : ∀ w ∈ tuples L m, shift w ≤ n) :
    ∑ w ∈ tuples L m, weight B L (n-shift w) ≤ (L:ℝ)^m * δ^2 := by
  unfold weight
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.total ((shortSet L).filter (fun q => B < q))
    (fun _ h => ⟨(shortMem.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)) (by positivity : 0 ≤ (L:ℝ)^m))
  rw [mul_sum]
  apply sum_le_sum
  intro q h
  obtain ⟨mem,hq⟩ := mem_filter.mp h
  obtain ⟨pr,hi⟩ := shortMem.mp mem
  exact charge many pr (t.flat q pr hq) hi legal

end
end Representation
