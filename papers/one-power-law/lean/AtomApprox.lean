import AtomCount

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A periodic approximation in density with no threshold on k.
The upper density bound scales as the inverse prime cutoff. -/
open Spread.Binary

lemma discard_first (ep : 0 < ε) (hi : 1/ε ≤ a) (sq : (2^a)^2 ≤ X) :
    ((2^a:ℕ):ℝ) ≤ ε * X := by
  have low : (1:ℝ)/ε ≤ ((2^a:ℕ):ℝ) :=
    hi.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le)
  have lt := (div_le_iff₀ ep).mp low
  have bound : ((2^a:ℕ):ℝ)^2 ≤ (X:ℝ) := by exact_mod_cast sq
  have h := mul_le_mul_of_nonneg_left bound ep.le
  nlinarith only [h,mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg (α:=ℝ) (2^a))]

theorem approx_error (bp : 0 < B) (per : cycle B T) (kp : 0 < k)
    (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Branch.freq X (deviate B T k δ) ≤ ε + (8:ℝ)^k/δ/B := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨K,prep⟩ := eventually_atTop.mp (eventually_ready per.1 dp m 0)
    obtain ⟨R,big⟩ := exists_nat_gt (1/ε)
    let A := max K R + 1
    have ap : 0 < A := Nat.succ_pos _
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2^(A*(2*width m)))] with X xp bound
    obtain ⟨L,lb,le,limit⟩ := cut xp ap bound
    let S := (Ioc 0 X).filter (deviate B T (m+1) δ)
    let U := S.filter (fun n => ¬ n ≤ 2^(width m*L))
    have low : A ≤ width m*L := lb.trans (Nat.le_mul_of_pos_left _ (width_pos _))
    rw [Spread.Binary.budget,mul_assoc] at le
    have high : size U ≤ (8:ℝ)^(m+1)/δ*(X*(1/(B:ℝ))) :=
      basic_transfer bp dp per (ap.trans_le low)
        (fun j hj => prep j (by unfold A at low;omega))
        (fun n hn => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2) le
        (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
        (fun n hn => (mem_filter.mp (mem_filter.mp hn).1).2)
    have eq : size S = size (S.filter (fun n => n ≤ 2^(width m*L))) + size U := by
      unfold size U
      rw [← Nat.cast_add,card_filter_add_card_filter_not]
    have sub : S.filter (fun n => n ≤ 2^(width m*L)) ⊆ Ioc 0 (2^(width m*L)) := by
      intro n hn
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1,(mem_filter.mp hn).2⟩
    have small := size_mono sub
    simp only [size,Nat.card_Ioc,Nat.sub_zero] at small
    have t := discard_first ep (big.le.trans (show (R:ℝ) ≤ (width m*L:ℕ) by
      exact_mod_cast (show R ≤ width m*L by unfold A at low;omega))) limit
    change size S/(X:ℝ) ≤ _
    rw [div_le_iff₀ (by positivity),eq]
    exact (add_le_add (small.trans t) high).trans_eq (by ring)

theorem approx (kp : 0 < k) (dp : 0 < δ) (ep : 0 < ε) :
    ∃ D, ∀ B ≥ D, ∀ T, cycle B T →
      ∀ᶠ X : ℕ in atTop, Branch.freq X (deviate B T k δ) ≤ ε := by
  obtain ⟨D,bd⟩ := exists_nat_gt ((8:ℝ)^k/δ/(ε/2))
  refine ⟨D+1,?_⟩
  intro B ge T per
  have bp : 0 < B := by omega
  have sm : (8:ℝ)^k/δ/B ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (bd.le.trans (by exact_mod_cast (show D ≤ B by omega)))
  filter_upwards [approx_error bp per kp dp (half_pos ep)] with X h
  linarith only [sm,h]

end
end LocalLaw
