import Rigidity.Separation
import Mathlib.Tactic.Linarith
import Rigidity.Windows
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Genuine entropy implications, then the two conditional comparisons.
No probabilistic transfer or tree conversion is inferred from the entropy
calculation alone. -/
namespace Rigidity
open Finset Filter Real Module
open scoped Classical Topology

variable {k r : ℕ} (F : EntropyFlag k r) (W : Fin (r+1) → RowSpace k)

private lemma push_sum {X Y : Type*} [Fintype X] [Fintype Y] (q : X → Y)
    (p : X → ℝ) (f : Y → ℝ) :
    ∑ y, finitePush q p y * f y = ∑ x, p x * f (q x) := by
  rw [← sum_fiberwise univ q (fun x => p x * f (q x))]
  refine sum_congr rfl fun y _ => ?_
  unfold finitePush
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem partitionEntropy_push {X Y : Type*} [Fintype X] [Fintype Y] (q : X → Y)
    (p : X → ℝ) (R : Y → Y → Prop) :
    partitionEntropy (finitePush q p) R = partitionEntropy p (fun x y => R (q x) (q y)) := by
  have hm (x : X) : blockMass (finitePush q p) R (q x) =
      blockMass p (fun u v => R (q u) (q v)) x := by
    simpa only [blockMass, mul_ite, mul_one, mul_zero] using
      push_sum q p (fun y => if R (q x) y then 1 else 0)
  unfold partitionEntropy
  rw [push_sum q p (fun y => log (blockMass (finitePush q p) R y))]
  simp_rw [hm]

/-- Entropy is unchanged by merging the constant columns. -/
theorem cosetEntropy_eq_projected (ht : subflagTest F W) (i : Fin (r+1)) :
    cosetEntropy F W i = projectedEntropy F W i := by
  unfold projectedEntropy
  rw [partitionEntropy_push]
  unfold cosetEntropy
  congr 1
  funext x y
  apply propext
  change liftBits x - liftBits y ∈ W i ↔
    (diagonalLine k).mkQ (liftBits x) - (diagonalLine k).mkQ (liftBits y) ∈
      (W i).map (diagonalLine k).mkQ
  rw [← map_sub, ← Submodule.mem_comap, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_eq_left.mpr (ht.2 i).1]

private lemma rank_projected (V : RowSpace k) (h : diagonalLine k ≤ V) :
    finrank ℚ (V.map (diagonalLine k).mkQ) + finrank ℚ (diagonalLine k) = finrank ℚ V := by
  have hh := LinearMap.finrank_range_add_finrank_ker ((diagonalLine k).mkQ.comp V.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_subtype, inf_eq_right.mpr h] at hh
  exact hh

theorem rankCost_eq_projected (ht : subflagTest F W) (i : Fin (r+1)) :
    rankCost F W i = ((finrank ℚ ((F.V i).map (diagonalLine k).mkQ) -
      finrank ℚ ((W i).map (diagonalLine k).mkQ) : ℕ) : ℝ) := by
  unfold rankCost
  rw [← rank_projected (F.V i) (F.aboveDiagonal i).le, ← rank_projected (W i) (ht.2 i).1,
    Nat.add_sub_add_right]

theorem cosetEntropy_nonneg (i : Fin (r+1)) : 0 ≤ cosetEntropy F W i := by
  unfold cosetEntropy partitionEntropy
  apply neg_nonneg.mpr
  refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (F.nonneg i x) ?_
  apply Real.log_nonpos
  · unfold blockMass
    exact sum_nonneg fun y _ => by split <;> simp [F.nonneg]
  · unfold blockMass
    refine le_trans ?_ (F.total i).le
    exact sum_le_sum fun y _ => by split <;> simp [F.nonneg]

theorem entropySurplus_zero (b : ℝ) :
    entropySurplus F W 0 = entropySurplus F W b +
      b * (cosetEntropy F W (Fin.last r) - rankCost F W (Fin.last r)) := by
  have h (i : Fin (r+1)) : stageLength F 0 i =
      stageLength F b i + if i = Fin.last r then b else 0 := by
    by_cases hi : i = Fin.last r
    · subst i
      simp [stageLength]
    · have hj : i.val < r := by
        have hm := (Fin.le_last i).lt_of_ne hi
        exact hm
      simp [stageLength, hi, hj]
  unfold entropySurplus
  simp_rw [h, add_mul, ite_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]

/-- Lower the last endpoint to zero with the same law. The extra rank
cost is precisely the terminal payment in the strict criterion. -/
theorem strictEntropy_weak {b : ℝ} (hb : strictEntropy F b) : weakEntropy F := by
  intro U hu
  by_cases hp : ∃ i, 0 < rankCost F U i
  · rw [entropySurplus_zero F U b, mul_sub]
    have h := hb.2.2 U hu hp
    have hh := mul_nonneg hb.1.le (cosetEntropy_nonneg F U (Fin.last r))
    linarith
  · refine sum_nonneg fun i _ => ?_
    have hd : rankCost F U i ≤ 0 := le_of_not_gt fun h => hp ⟨i, h⟩
    refine mul_nonneg ?_ (sub_nonneg.mpr (hd.trans (cosetEntropy_nonneg F U i)))
    unfold stageLength
    apply sub_nonneg.mpr
    split
    · exact (F.descending (show i < _ from Nat.lt_succ_self i.val)).le
    · exact (F.timeRange i).1.le

theorem separationTimes_bounded (k : ℕ) : (1 : ℝ) ∈ upperBounds (separationTimes k) := by
  intro a ha
  rcases Set.mem_insert_iff.mp ha with h | ⟨_, _, G, _, i, hi, _⟩
  · exact h.le.trans zero_le_one
  · exact hi.trans (G.timeRange i).2

theorem separationThreshold_mem_unit (k : ℕ) :
    separationThreshold k ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (0 : ℝ) ∈ separationTimes k := Set.mem_insert _ _
  exact ⟨le_csSup ⟨1, separationTimes_bounded k⟩ h, csSup_le ⟨0, h⟩ (separationTimes_bounded k)⟩

theorem separatingStrict_lt_threshold {b : ℝ} (hb : separatingStrictEntropy F b) :
    b < separationThreshold k := by
  have hm : F.time (Fin.last r) ∈ separationTimes k :=
    Set.mem_insert_of_mem _ ⟨(F.timeRange _).1, r, F, strictEntropy_weak F hb.1,
      Fin.last r, le_rfl, hb.2⟩
  exact hb.1.2.1.trans_le (le_csSup ⟨1, separationTimes_bounded k⟩ hm)

theorem fullStrict_lt_threshold {b : ℝ} (hb : fullStrictEntropy F b) :
    b < separationThreshold k := by
  apply separatingStrict_lt_threshold F
  refine ⟨hb.1, ?_⟩
  rw [hb.2.2]
  intro i j hij
  refine ⟨fun u => if u = i then 1 else 0, Submodule.mem_top, ?_⟩
  simp [Ne.symm hij]

/-- The separated event allows a nonzero diameter and only asks for
distinguishability above the lower cut, so the original witnesses work. -/
theorem fgkEvent_separated {c a δ D : ℝ} {A : Finset ℕ}
    (hac : a ≤ c) (hD : 1 ≤ D) (h : fgkEvent k c D A) :
    separatedEvent k a δ D A := by
  obtain ⟨L, s, hk, hL⟩ := h
  have hcut (U : Finset ℕ) (hU : U ∈ L) :
      U.filter (fun i : ℕ => D ^ a ≤ (i : ℝ)) = U := by
    refine filter_eq_self.mpr fun i hi => ?_
    exact (Real.rpow_le_rpow_of_exponent_le hD hac).trans
      (mem_filter.mp ((hL U hU).1 hi)).2
  refine ⟨L, hk, fun U hU i hi => (mem_filter.mp ((hL U hU).1 hi)).1, ?_, ?_⟩
  · intro U hU V hV he
    exact (hcut U hU).symm.trans (he.trans (hcut V hV))
  · intro U hU V hV
    have eq : ∑ i ∈ U, (i : ℝ) = ∑ i ∈ V, (i : ℝ) := by
      simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ))
        ((hL U hU).2.trans (hL V hV).2.symm)
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hD) _).le)

theorem fgkProb_le_separated {c a δ D : ℝ} (hac : a ≤ c) (hD : 1 ≤ D) :
    logProb D (fgkEvent k c D) ≤ logProb D (separatedEvent k a δ D) := by
  exact logProb_mono fun _ _ he => fgkEvent_separated hac hD he

/-- No positivity assumption on β is needed for the probability upper
bound. Empty feasible sets use the real supremum convention. -/
theorem beta_le_separation_of_decay (hd : separatedDecay k) :
    beta k ≤ separationThreshold k := by
  refine Real.sSup_le (fun c hc => ?_) (separationThreshold_mem_unit k).1
  by_contra! h
  obtain ⟨a, ha, hac⟩ := exists_between h
  obtain ⟨δ, _, hd'⟩ := hd.2 a ha (hac.trans hc.1)
  have bad : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hc.2 hd' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hD =>
      fgkProb_le_separated hac.le hD)
  exact not_le.mpr zero_lt_one bad

theorem separation_le_mul_beta_of_conversion {C : ℝ} (hC : 0 < C)
    (hconvert : flagConversion k C) (htransfer : strictFlagTransfer k) :
    separationThreshold k ≤ C * beta k := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  intro a ha
  rcases Set.mem_insert_iff.mp ha with he | ⟨_, m, G, hw, hs⟩
  · exact he.le.trans (mul_nonneg hC.le (beta_nonneg k))
  rw [mul_comm, ← div_le_iff₀ hC]
  apply le_of_forall_lt_imp_le_of_dense
  intro u hu
  by_cases h : 0 < u
  · obtain ⟨n, J, b, hub, hb⟩ := hconvert.2.2 m G a hw hs u h hu
    have hbd : BddAbove {c | fgkGood k c} := ⟨1, fun _ hc => hc.1.le⟩
    exact hub.le.trans (le_csSup hbd (htransfer.2 n J b hb))
  exact (le_of_not_gt h).trans (beta_nonneg k)

/-- Each of the three hypotheses is a separate open mathematical input.
The numerical value of an optimal constant is not required here. -/
theorem comparison_of_flag_inputs {C : ℝ} (hC : 0 < C)
    (hdecay : ∀ k : ℕ, 2 ≤ k → separatedDecay k)
    (hconvert : ∀ k : ℕ, 2 ≤ k → flagConversion k C)
    (htransfer : ∀ k : ℕ, 2 ≤ k → strictFlagTransfer k) :
    separationComparison := by
  exact ⟨C, hC, fun n hn => ⟨beta_le_separation_of_decay (hdecay n hn),
    separation_le_mul_beta_of_conversion hC (hconvert n hn) (htransfer n hn)⟩⟩

/-! Non-vacuity check. The three equally likely columns 00, 01 and 10
have distinct classes modulo constants. The law need not be positive
at 11. No test with positive rank cost other than the diagonal exists. -/
section TwoRows

private def twoBits (a b : Bool) : BitColumn 2 := fun i => if i = 0 then a else b

private lemma sum_twoBits (f : BitColumn 2 → ℝ) :
    ∑ x, f x = (f (twoBits true true) + f (twoBits true false)) +
      (f (twoBits false true) + f (twoBits false false)) := by
  let e : Bool × Bool ≃ BitColumn 2 :=
    { toFun := fun p => twoBits p.1 p.2
      invFun := fun x => (x 0, x 1)
      left_inv := fun p => by simp [twoBits]
      right_inv := fun x => by
        funext i
        have h : i = 0 ∨ i = 1 := by omega
        rcases h with rfl | rfl <;> simp [twoBits] }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

private lemma rank_diag_two : finrank ℚ (diagonalLine 2) = 1 := by
  refine finrank_span_singleton ?_
  intro h
  have he := congrFun h (0 : Fin 2)
  simp at he

private lemma rank_top_two : finrank ℚ (⊤ : RowSpace 2) = 2 := by
  rw [finrank_top, finrank_pi, Fintype.card_fin]

private lemma mem_diag_two (v : Fin 2 → ℚ) : v ∈ diagonalLine 2 ↔ v 0 = v 1 := by
  unfold diagonalLine
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  intro h
  refine ⟨v 0, ?_⟩
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [h]

private lemma twoGenerated :
    Submodule.span ℚ (Set.range (@liftBits 2) ∩ ((⊤ : RowSpace 2) : Set (Fin 2 → ℚ))) = ⊤ := by
  apply top_unique
  intro v _
  let S := Submodule.span ℚ (Set.range (@liftBits 2) ∩ ((⊤ : RowSpace 2) : Set (Fin 2 → ℚ)))
  have h (x : BitColumn 2) : liftBits x ∈ S :=
    Submodule.subset_span ⟨⟨x, rfl⟩, Submodule.mem_top⟩
  have hv : v = v 0 • liftBits (twoBits true false) + v 1 • liftBits (twoBits false true) := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [liftBits, twoBits]
  rw [hv]
  exact S.add_mem (S.smul_mem _ (h _)) (S.smul_mem _ (h _))

private noncomputable def threeLaw (x : BitColumn 2) : ℝ :=
  if x 0 && x 1 then 0 else 1/3

private noncomputable def twoFlag (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : EntropyFlag 2 0 where
  V := fun _ => ⊤
  aboveDiagonal := by
    intro _
    apply lt_of_le_of_ne le_top
    intro h
    have hr := rank_diag_two
    rw [h, rank_top_two] at hr
    contradiction
  growing := fun {i j} hij => (hij.ne (by omega)).elim
  generated := fun _ => twoGenerated
  time := fun _ => t
  timeRange := fun _ => ht
  descending := fun {i j} hij => (hij.ne (by omega)).elim
  law := fun _ => threeLaw
  nonneg := fun _ _ => by unfold threeLaw; split <;> norm_num
  total := fun _ => by rw [sum_twoBits]; norm_num [threeLaw, twoBits]
  supported := fun _ _ h => False.elim (h Submodule.mem_top)

private lemma threeLaw_entropy :
    partitionEntropy threeLaw (fun x y => liftBits x - liftBits y ∈ diagonalLine 2) = log 3 := by
  unfold partitionEntropy blockMass
  simp_rw [sum_twoBits, mem_diag_two]
  norm_num [threeLaw, twoBits, liftBits, one_div, Real.log_inv]
  rw [show log (1 / 3) = - log 3 by rw [one_div, Real.log_inv]]
  ring

private lemma twoFlag_strict {t b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 < b) (hbt : b < t) (hp : b < (t-b) * (log 3 - 1)) :
    strictEntropy (twoFlag t ht) b := by
  refine ⟨hb, hbt, ?_⟩
  intro U hu hpos
  obtain ⟨i, hi⟩ := hpos
  have hU : U = fun _ => diagonalLine 2 := by
    have hlu := (hu.2 i).1
    have eq : diagonalLine 2 = U i := by
      refine Submodule.eq_of_le_of_finrank_le hlu ?_
      change 0 < ((finrank ℚ (⊤ : RowSpace 2) - finrank ℚ (U i) : ℕ) : ℝ) at hi
      rw [rank_top_two] at hi
      rw [rank_diag_two]
      have hlt : 0 < 2 - finrank ℚ (U i) := by exact_mod_cast hi
      omega
    funext j
    rw [show j = i by omega, eq]
  rw [hU]
  have hcost (j : Fin 1) : rankCost (twoFlag t ht) (fun _ => diagonalLine 2) j = 1 := by
    change ((finrank ℚ (⊤ : RowSpace 2) - finrank ℚ (diagonalLine 2) : ℕ) : ℝ) = 1
    rw [rank_top_two, rank_diag_two]
    norm_num
  have hent (j : Fin 1) : cosetEntropy (twoFlag t ht) (fun _ => diagonalLine 2) j = log 3 :=
    threeLaw_entropy
  unfold entropySurplus
  let _inst : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_unique, hcost, hcost, hent, mul_one]
  simpa [stageLength, twoFlag] using hp

theorem twoRows_fullStrict_witness :
    ∃ G : EntropyFlag 2 0, fullStrictEntropy G (8/100) := by
  have ht : (99/100 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨twoFlag _ ht, twoFlag_strict ht (by norm_num) (by norm_num) ?_, ?_, rfl⟩
  · linarith [Real.log_three_gt_d9]
  · change (99/100 : ℝ) < 1
    norm_num

theorem separationThreshold_two : separationThreshold 2 = 1 := by
  have ht : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hs := twoFlag_strict (b := 8/100) ht (by norm_num) (by norm_num)
    (by linarith [Real.log_three_gt_d9])
  have hm : (1 : ℝ) ∈ separationTimes 2 := by
    refine Set.mem_insert_of_mem _ ⟨zero_lt_one, 0, twoFlag _ ht, strictEntropy_weak _ hs,
      0, le_rfl, ?_⟩
    intro i j hij
    refine ⟨fun u => if u = i then 1 else 0, Submodule.mem_top, ?_⟩
    simp [Ne.symm hij]
  exact le_antisymm (separationThreshold_mem_unit 2).2 (le_csSup ⟨1, separationTimes_bounded 2⟩ hm)

end TwoRows
end Rigidity
