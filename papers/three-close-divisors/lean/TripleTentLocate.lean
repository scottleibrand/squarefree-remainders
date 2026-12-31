import TripleTentBands
namespace TripleCount.Tent
open Real TripleEntropy Filter
noncomputable section
variable {v w : ℝ} {K : ℕ}

lemma split (hk : 0 < K) (hw : 0 < w) (gap : 6*w ≤ log 3 - 1/v) :
    ∃ j ≤ bendIndex v K,
    (∀ i < j, pulse w (low v w) (baseline v K i) = 0) ∧
    (∀ i ∈ Finset.Ico j (bendIndex v K), pulse w (high w) (baseline v K i) = 0) := by
  classical
  have h : ∃ i, baseline v K i ≤ 1/v + 3*w := by
    refine ⟨bendIndex v K,?_⟩
    simp only [baseline,lt_self_iff_false,↓reduceIte];linarith
  have fin : baseline v K (bendIndex v K) ≤ 1/v + 3*w := by
    simp only [baseline,lt_self_iff_false,↓reduceIte];linarith
  refine ⟨Nat.find h,Nat.find_min' h fin,?_,?_⟩
  · intro i hi
    have k := lt_of_not_ge (Nat.find_min h hi)
    apply out
    unfold low
    linarith [le_abs_self (baseline v K i-(1/v+2*w))]
  · intro i hi
    have k := (baseMono hk v (Finset.mem_Ico.mp hi).1).trans (Nat.find_spec h)
    apply out
    unfold high
    linarith [neg_le_abs (baseline v K i-(log 3-2*w))]

theorem localization (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hw : 0 < w) (gap : 6*w ≤ log 3 - 1/v) :
    ∃ ξ M : ℝ, 0 < ξ ∧ ξ ≤ 1/10 ∧ 0 < M ∧ ∀ᶠ K : ℕ in atTop,
    Localized v w ξ K ∧ M*K ≤ mass w (high w) (baseline v K) (bendIndex v K) ∧
      M*K ≤ mass w (low v w) (baseline v K) (bendIndex v K) := by
  obtain ⟨A,pa,highs⟩ := linearMass hv eq hw (c:=high w)
    (by unfold high;linarith) (by unfold high;linarith)
  obtain ⟨B,pb,lows⟩ := linearMass hv eq hw (c:=low v w)
    (by unfold low;linarith) (by unfold low;linarith)
  obtain ⟨x,hx,fx⟩ := cover hv eq (c:=log 3-w) (by linarith) (by linarith)
  let ξ := min ((x-3/2)/2) (1/10)
  have px : 0 < ξ := lt_min (by linarith [hx.1]) (by norm_num)
  have sx : 3/2+2*ξ ≤ x := by linarith [show ξ ≤ (x-3/2)/2 from min_le_left _ _]
  refine ⟨ξ,min A B,px,min_le_right _ _,lt_min pa pb,?_⟩
  filter_upwards [highs,lows,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ξ))] with K a b hk big
  have pk : (0:ℝ) < K := by positivity
  refine ⟨⟨(mul_pos pa pk).trans_le a,(mul_pos pb pk).trans_le b,?_,split hk hw gap⟩,
    (mul_le_mul_of_nonneg_right (min_le_left _ _) pk.le).trans a,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) pk.le).trans b⟩
  intro k kr pos
  have lo : x < node K (k+1) := by
    by_contra! bad
    have z := (bendAnti bad).trans (meanEdges hk k).1
    simp only [baseline,kr,↓reduceIte,baseBefore hv eq hk kr,high] at pos
    have outp : pulse w (log 3-2*w) (reference K k) = 0 :=
      out (by linarith [le_abs_self (reference K k-(log 3-2*w))])
    linarith
  have d := (lt_div_iff₀ pk).mp lo
  push_cast at d
  linarith only [d,(div_le_iff₀ px).mp big,mul_le_mul_of_nonneg_right sx pk.le]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.localization
