import RepairLower

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap
variable {γ ε : ℝ}

lemma member_sizes (mp : 0 < M) (h : Pattern j b M L) (lx : (2:ℝ)^L ≤ X) (logx : 1 ≤ log X) :
    ((rangeSet L).card:ℝ) ≤ factor * log X ∧ ((steps b M).card:ℝ) ≤ factor * log X := by
  have z := schedule_size lx logx
  have t : (rangeSet L).card ≤ L+4 := by
    unfold rangeSet
    have := card_insert_le 1 (insert 3 (cuts L))
    have := card_insert_le 3 (cuts L)
    have := number L
    omega
  have last := h.fits (M-1) (by omega)
  exact ⟨(by exact_mod_cast t : ((rangeSet L).card:ℝ) ≤ (L:ℝ)+4).trans z,
    (by exact_mod_cast (step_card b M).trans (by omega : M ≤ L+4)
      : ((steps b M).card:ℝ) ≤ (L:ℝ)+4).trans z⟩

lemma single_low (rd : Lower X η (factor*B) B) (xp : 0 < X) (logx : 1 ≤ B*log X)
    (h : Pattern j b M L) (mp : 0 < M) (lo : 2^L ≤ n) (nx : (N:ℝ) ≤ X)
    (height : (2:ℝ)^L ≤ X^B) :
    (1-X^(-η/2))*(N*(Early.α M/2)) ≤ component j b M n N + Repair.slack X η := by
  have a := member_sizes mp h height (by rwa [log_rpow xp])
  rw [log_rpow xp,←mul_assoc] at a
  have ok (e) (he : e ∈ steps b M) : e ≤ L := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp he
    exact h.fits i (mem_range.mp m)
  refine rd _ _ _ _ _ _ nx h.phase.1 h.odd h.inc a.1 a.2 ?_ ?_ (model h mp)
  · exact fun e he => (pow_le_pow_right₀ (by norm_num) (ok e he)).trans height
  intro i _ e he
  exact ((Nat.pow_le_pow_right (by decide) (ok e he)).trans lo).trans_lt (by omega)

def Common (X η B : ℝ) :=
  ∀ L n N : ℕ, 1 ≤ L → 2^L ≤ n → (N:ℝ) ≤ X → (2:ℝ)^L ≤ X^B →
    ∀ j b M : ℕ, Pattern j b M L → 0 < M →
    (1-X^(-η/2))*(N*(Early.α M/2)) ≤ component j b M n N + Repair.slack X η

theorem common (bp : 0 < B) (ep : 0 < η) (eu : η ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, Common X η B := by
  filter_upwards [lower (mul_pos factor_pos bp) ep eu bp,eventually_gt_atTop 0,
    (tendsto_log_atTop.const_mul_atTop bp).eventually (eventually_ge_atTop 1)] with X rd xp lg
  exact fun _ _ _ _ lo nx height _ _ _ h mp => single_low rd xp lg h mp lo nx height

theorem short (bp : 0 < B) (ep : 0 < η) (eu : η ≤ 1/2) :
    ∀ᶠ R : ℝ in atTop, ∀ L n N : ℕ, 1 ≤ L → 2^L ≤ n → n+N ≤ 2^(L+1) →
      (N:ℝ) ≤ R → (2:ℝ)^L ≤ R^B →
      (1-R^(-η/2))*(N*rate L) ≤ count n (n+N) + 6*(√R*R^(3*η)) := by
  filter_upwards [common bp ep eu] with X c
  intro L n N lp lo hi nx lx
  have v := c L n N lp lo nx lx
  have a := v 1 1 L ⟨.inl rfl,.inr rfl,fun i m => by omega⟩ lp
  have b := v 3 0 (L+1) ⟨.inr rfl,.inl rfl,fun i m => by omega⟩ (Nat.succ_pos L)
  rw [← exact_count lo hi,observed,rate]
  unfold Repair.slack at a b
  linarith only [a,b]

#print axioms short
end
end Repair
