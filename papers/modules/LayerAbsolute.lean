import LayerSieve
import LayerTail

/-! The absolute count uses the whole layer as error scale. This works
even if the cutoff leaves few or no viable choices. -/
namespace BinaryLayer
open Finset Filter Real
open scoped Classical
noncomputable section
variable {a b d n H k B r : ℕ} {η δ : ℝ}

lemma omitted_tail (odd : Odd n) (limit : 2^(a*r+1) ≤ B) :
    omitted B H k n ⊆ tail a r H k n := by
  intro s h
  obtain ⟨p,pb,pr,sm,e⟩ := missed odd h
  have lo : 2^(a*r+1) ≤ p^2 :=
    (limit.trans pb.le).trans (Nat.le_self_pow (by decide) _)
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1,
    p,lo,sm,e⟩

lemma small_cost (blk : Block a b d) (dp : 0 < δ) :
    ∃ L : ℕ, ∀ B ≥ L, ∀ H k n, interior a b H k → k ≤ H → Odd n → n < 2^(H+1) →
      ((omitted B H k n).card:ℝ) ≤ δ * H.choose k := by
  obtain ⟨s,hs⟩ := exists_nat_gt ((cost a:ℝ)/δ)
  let r := a+s
  have ar : a ≤ r := Nat.le_add_right ..
  have rp : 0 < (r:ℝ) := by exact_mod_cast blk.width.trans_le ar
  have cheap : (cost a:ℝ) ≤ (r:ℝ)*δ :=
    ((div_lt_iff₀ dp).mp hs).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s ≤ r from Nat.le_add_left ..)) dp.le)
  refine ⟨2^(a*r+1),?_⟩
  intro B big H k n inside kh odd small
  have ct : r*(omitted B H k n).card ≤ cost a * H.choose k :=
    (Nat.mul_le_mul_left _ (card_le_card (omitted_tail odd big))).trans
      (tail_cost blk inside kh small ar)
  apply le_of_mul_le_mul_left _ rp
  rw [← mul_assoc]
  exact (show (r:ℝ)*(omitted B H k n).card ≤ (cost a:ℝ)*H.choose k by exact_mod_cast ct).trans
    (mul_le_mul_of_nonneg_right cheap (by positivity))

lemma assembly (B H k n : ℕ) (e : |DigitLocal.expected B - 8/π^2| ≤ δ) (dp : 0 < δ)
    (sieve : |((screened B H k n).card:ℝ) - (viable H k n).card * DigitLocal.expected B| ≤
      δ * H.choose k)
    (tail : ((omitted B H k n).card:ℝ) ≤ δ * H.choose k) :
    |((good H k n).card:ℝ) - (viable H k n).card * (8/π^2)| ≤ 3*δ*H.choose k := by
  have h := card_le_card (sub_screened B H k n)
  have le : ((viable H k n).card:ℝ) ≤ H.choose k := by
    exact_mod_cast (card_le_card (show viable H k n ⊆ layer H k from filter_subset ..)).trans_eq
      (layer_card H k)
  have shift := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ)
    (viable H k n).card)).trans (mul_le_mul_of_nonneg_right le dp.le)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (viable H k n).card),← abs_mul,
    mul_sub] at shift
  rw [omitted,card_sdiff_of_subset (sub_screened ..),Nat.cast_sub h] at tail
  have l : ((good H k n).card:ℝ) ≤ (screened B H k n).card := by exact_mod_cast h
  rw [abs_le] at shift sieve ⊢
  constructor <;> linarith only [shift,tail,l,sieve]

theorem all_translates (blk : Block a b d) (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ H k n : ℕ, interior a b H k → K ≤ k → k+K ≤ H →
      Odd n → n < 2^(H+1) →
      |((good H k n).card:ℝ) - (viable H k n).card * (8/π^2)| ≤ η*H.choose k := by
  have dp : 0 < η/3 := by positivity
  obtain ⟨L,h⟩ := small_cost blk dp
  obtain ⟨B,hB,e⟩ := ((eventually_ge_atTop L).and
    (Metric.tendsto_nhds.mp DigitLocal.expected_limit (η/3) dp)).exists
  rw [Real.dist_eq] at e
  obtain ⟨K,kp,f⟩ := finite_sieve B dp
  refine ⟨K,kp,?_⟩
  intro H k n inside lo hi odd small
  simpa only [show 3*(η/3)=η by ring] using assembly B H k n e.le dp
    (f H k n lo hi) (h B hB H k n inside (by omega) odd small)

#print axioms all_translates
end
end BinaryLayer
