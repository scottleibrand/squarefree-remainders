import EarlyCRT
import PrimeDensity

/-! The fresh witnesses can be taken below L^(1+δ). When θ is positive
there are enough primes whose square orders exceed L. -/
namespace ShiftGap.Early
open Finset Real Filter
open scoped Classical
noncomputable section

lemma fresh (s : Finset ℕ) (r : ℕ) :
    ∃ t : Finset ℕ, Envelope.Good t ∧ Disjoint s t ∧ t.card = r := by
  induction r with
  | zero => exact ⟨∅,by simp [Envelope.Good]⟩
  | succ r ih =>
    obtain ⟨t,ok,dis,ct⟩ := ih
    obtain ⟨p,b,pr⟩ := Nat.exists_infinite_primes ((∑ q ∈ s ∪ t, q)+3)
    have new : p ∉ s ∪ t := by
      intro h
      have le : p ≤ ∑ q ∈ s ∪ t, q := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) h
      omega
    simp only [mem_union,not_or] at new
    refine ⟨insert p t,?_,disjoint_insert_right.mpr ⟨new.1,dis⟩,by rw [card_insert_of_notMem new.2,ct]⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact ⟨pr,by omega⟩
    exact ok _ h

lemma enough {K δ : ℝ} (kp : 0 < K) (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∃ B : ℕ, L ≤ B ∧
      log B ≤ (1+δ)*log L ∧ K*L ≤ (B.primeCounting:ℝ) := by
  have slow : ∀ᶠ x : ℝ in atTop, 8*K*(1+δ)*log x ≤ x^δ := by
    have pos : 0 < 8*K*(1+δ) := by positivity
    filter_upwards [(isLittleO_log_rpow_atTop dp).bound (inv_pos.mpr pos),eventually_ge_atTop 1]
      with x bd one
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg one),
      abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) δ)] at bd
    exact (le_inv_mul_iff₀ pos).mp bd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually slow,eventually_ge_atTop 128]
    with L sl large
  have x : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  have xp : 0 < (L:ℝ) := by linarith
  let N := (L:ℝ)^(1+δ)
  let B := ⌊N⌋₊
  have big : L ≤ B := Nat.le_floor (by
    apply le_trans (rpow_one (L:ℝ)).symm.le
    exact rpow_le_rpow_of_exponent_le x.le (by linarith))
  have b : 1 < (B:ℝ) := x.trans_le (Nat.cast_le.mpr big)
  have cost : log B ≤ (1+δ)*log L := by
    rw [← log_rpow xp]
    exact log_le_log (by linarith) (Nat.floor_le (by unfold N;positivity))
  refine ⟨B,big,cost,?_⟩
  apply le_of_mul_le_mul_right _ (log_pos b)
  have eq : N = (L:ℝ)*(L:ℝ)^δ := by unfold N;rw [rpow_add xp,rpow_one]
  have close : N < (B:ℝ)+1 := Nat.lt_floor_add_one N
  have a := mul_le_mul_of_nonneg_left sl xp.le
  have c := mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ K*L)
  linarith [Window.cheb (large.trans big)]

lemma short_count {L : ℕ} {t : Finset ℕ} (ht : Envelope.Good t)
    (short : ∀ q ∈ t, period q ≤ L) : Envelope.θ * t.card ≤ L := by
  have h (q : ℕ) (hq : q ∈ t) : (1:ℝ) ≤ L * Rankin.density q := by
    rw [Rankin.density,mul_one_div]
    have p : 0 < period q := (finOrder (ht q hq)).orderOf_pos
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast short q hq)
  have c := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at c
  have a := mul_le_mul_of_nonneg_left c Envelope.nonneg
  have b := mul_le_mul_of_nonneg_left (Envelope.mass_bound ht) (Nat.cast_nonneg (α:=ℝ) L)
  linarith

lemma ample {L B : ℕ} (big : 2 ≤ L)
    (en : (4+1/Envelope.θ)*L ≤ (B.primeCounting:ℝ)) :
    L ≤ (B.primesLE.filter (fun q => L < q ∧ (0 < Envelope.θ → L < period q))).card := by
  let P := B.primesLE
  let T := P.filter (fun q => L < q ∧ (0 < Envelope.θ → L < period q))
  let U := P.filter (fun q => L < q ∧ 0 < Envelope.θ ∧ period q ≤ L)
  have valid : Envelope.Good U := by
    intro q h
    obtain ⟨p,l,_⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp p).2,big.trans_lt l⟩
  have small : (U.card:ℝ) ≤ 1/Envelope.θ*L := by
    by_cases pos : 0 < Envelope.θ
    · rw [one_div,le_inv_mul_iff₀ pos]
      exact short_count valid (fun _ h => (mem_filter.mp h).2.2.2)
    have emp : U = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => pos (mem_filter.mp h).2.2.1)
    rw [emp,card_empty,Nat.cast_zero]
    exact mul_nonneg (div_nonneg zero_le_one Envelope.nonneg) (Nat.cast_nonneg _)
  have sub : P ⊆ (range (L+1) ∪ U) ∪ T := by
    intro q h
    by_cases gt : L < q
    · by_cases a : 0 < Envelope.θ → L < period q
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,gt,a⟩))
      push Not at a
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨h,gt,a⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_range.mpr (by omega)))))
  have sum : (B.primeCounting:ℝ) ≤ (L:ℝ)+1 + U.card + T.card := by
    have a := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
    rw [card_range,show P.card = _ from Nat.primesLE_card_eq_primeCounting B] at a
    exact_mod_cast a
  change L ≤ T.card
  exact Nat.cast_le.mp (show (L:ℝ) ≤ T.card by linarith [show 2 ≤ (L:ℝ) by exact_mod_cast big])

theorem supply (s : Finset ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ r ≤ L, ∃ B : ℕ, L ≤ B ∧ log B ≤ (1+δ)*log L ∧
      ∃ t : Finset ℕ, Envelope.Good t ∧ Disjoint s t ∧ t.card = r ∧
        (∀ q ∈ t, q ≤ B) ∧ (0 < Envelope.θ → ∀ q ∈ t, L < period q) := by
  have k : 0 < 4+1/Envelope.θ :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg zero_le_one Envelope.nonneg)
  filter_upwards [enough k pos,eventually_ge_atTop 2,eventually_ge_atTop (∑ q ∈ s, q)]
    with L h big size
  obtain ⟨B,high,cost,en⟩ := h
  intro r hr
  obtain ⟨t,sub,c⟩ := exists_subset_card_eq (hr.trans (ample big en))
  refine ⟨B,high,cost,t,?_,?_,c,?_,?_⟩
  · intro q hq
    obtain ⟨p,l,_⟩ := mem_filter.mp (sub hq)
    exact ⟨(Nat.mem_primesLE.mp p).2,big.trans_lt l⟩
  · apply disjoint_left.mpr
    intro q hq h
    exact not_lt_of_ge ((single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq).trans size)
      (mem_filter.mp (sub h)).2.1
  · exact fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp (sub h)).1).1
  exact fun p _ h => (mem_filter.mp (sub h)).2.2 p

end
end ShiftGap.Early
