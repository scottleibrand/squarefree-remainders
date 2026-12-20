import SurviveBudget
import CoverTail
import Rotate

/-! Consequences of one cutoff that leaves a positive margin in every
noncover. This condition does not itself require sparsity. -/
namespace ShiftGap.Envelope
open Finset Real Orders Rankin Filter
open scoped Classical
noncomputable section

variable {s t : Finset ℕ} {γ : ℝ} {n : ℕ}

lemma covered_zero (h : Covers s n) : fraction s n = 0 := by
  have emp : left s n (cycle s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨q,hq,hit⟩ := h (1+i)
    exact (left_mem.mp hi).2 q hq hit
  simp [fraction,count,emp]

lemma separates.window (gap : separates t γ) (ht : Good t) (nc : ¬Covers t n)
    (hs : Good s) (L : ℕ) :
    L*γ ≤ (count s n L:ℝ) + s.card + cycle t := by
  have h := mul_le_mul_of_nonneg_left (gap n nc s hs) (Nat.cast_nonneg (α:=ℝ) L)
  linarith [(interval ht n L).1,add_cost (t:=t) hs n L]

lemma separates.full (gap : separates t γ) (ht : Good t) (nc : ¬Covers t n)
    (hs : Good s) : γ ≤ fraction s n := by
  by_contra! lt
  obtain ⟨L,hL⟩ := exists_nat_gt (((s.card:ℝ)+cycle t+cycle s)/(γ-fraction s n))
  have over := (div_lt_iff₀ (sub_pos.mpr lt)).mp hL
  linarith [gap.window ht nc hs L,(interval hs n L).2]

lemma separates.fixed (gap : separates t γ) (ht : Good t) (gp : 0 < γ) (n : ℕ) :
    Obstruction n ↔ Covers t n := by
  refine ⟨?_,fun co => ⟨t,ht,co⟩⟩
  rintro ⟨s,hs,co⟩
  by_contra nc
  exact gp.not_ge ((gap.full ht nc hs).trans_eq (covered_zero co))

lemma separates.uniform (gap : separates t γ) (ht : Good t) (gp : 0 < γ) :
    ∀ᶠ L : ℕ in atTop, ∀ n, ¬Obstruction n → ∀ s, Good s →
      L*(γ/2) ≤ (count s n L:ℝ) + s.card := by
  obtain ⟨N,high⟩ := exists_nat_gt ((cycle t:ℝ)/(γ/2))
  filter_upwards [eventually_ge_atTop N] with L hl
  intro n no s hs
  have big := (div_le_iff₀ (by positivity : 0 < γ/2)).mp (high.le.trans (Nat.cast_le.mpr hl))
  have a := gap.window ht (fun co => no ⟨t,ht,co⟩) hs L
  linarith

theorem theta_iff (hyp : sparse) : 0 < θ ↔ NoCover := by
  constructor
  · rintro pos n ⟨s,hs,co⟩
    exact pos.not_ge ((lower hs n).trans_eq (covered_zero co))
  intro no
  obtain ⟨t,ht,γ,gp,gap⟩ := separate hyp
  refine gp.trans_le (le_csInf values_nonempty ?_)
  rintro _ ⟨s,n,hs,rfl⟩
  exact gap.full ht (fun co => no n ⟨t,ht,co⟩) hs

lemma cover_same {m : ℕ} (he : m ≡ n [MOD modulus s]) : Covers s m ↔ Covers s n := by
  apply forall_congr'
  intro e
  apply exists_congr
  intro q
  refine and_congr_right (fun hq => same (he.of_dvd ?_))
  exact dvd_prod_of_mem (fun p => p^2) hq

/-- One finite union of progression classes accounts for all periodic obstructions. -/
theorem periodic_obstruction (hyp : sparse) :
    ∃ D : ℕ, 0 < D ∧ ∃ R ⊆ range D, ∀ n, Obstruction n ↔ n % D ∈ R := by
  obtain ⟨t,ht,γ,gp,gap⟩ := separate hyp
  let D := modulus t
  have pos : 0 < D := prod_pos (fun q hq => pow_pos (ht q hq).1.pos _)
  refine ⟨D,pos,(range D).filter (Covers t),filter_subset ..,?_⟩
  intro n
  rw [mem_filter,mem_range,and_iff_right (Nat.mod_lt n pos),gap.fixed ht gp]
  exact cover_same (show n ≡ n%D [MOD D] by simp [Nat.ModEq])

end
end ShiftGap.Envelope
