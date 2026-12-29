import Rigidity.WholeData

/-! The loss from a missing coordinate is the number of integer cell
grades between its pivot and its upper cutoff. Removing an initial gap
can only raise the average loss, since lower grades have a larger span.
The jump cells are removed separately at a bounded cost. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

private theorem split_integer_cells (f : ℕ → ℝ) {v l h : ℕ} (hv : v ≤ l) (hl : l ≤ h) :
    (∑ g ∈ Ioc v l, f g) + (∑ g ∈ Ioc l h, f g) = ∑ g ∈ Ioc v h, f g := by
  have hd : Disjoint (Ioc v l) (Ioc l h) := by
    rw [disjoint_left]
    intro g h₁ h₂
    exact (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  have hu : Ioc v l ∪ Ioc l h = Ioc v h := by
    ext g
    simp only [mem_union,mem_Ioc]
    omega
  rw [← sum_union hd,hu]

private theorem grade_layers {d : ℕ} (a : Fin d → ℕ) (H : ℕ) (h : ∀ j, a j ≤ H) :
    (∑ g ∈ Ioc 0 H, (gradeCount a g : ℝ)) = ∑ j, (a j : ℝ) := by
  simp only [gradeCount,← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he : (Ioc 0 H).filter (fun g => g ≤ a j) = Ioc 0 (a j) := by
    ext g
    have := h j
    simp only [mem_filter,mem_Ioc]
    omega
  rw [sum_boole,he,Nat.card_Ioc,Nat.sub_zero]

private def lowerGrade {r : ℕ} (H : Fin (r+1) → ℕ) (i : Fin (r+1)) : ℕ :=
  if h : i.val < r then H ⟨i.val+1,by omega⟩ else 0

private theorem stage_telescope {r : ℕ} (H : Fin (r+1) → ℕ) (f : ℕ → ℝ)
    (h : ∀ i, lowerGrade H i ≤ H i) :
    (∑ i, ∑ g ∈ Ioc (lowerGrade H i) (H i), f g) = ∑ g ∈ Ioc 0 (H 0), f g := by
  let T (i : ℕ) := if e : i < r+1 then ∑ g ∈ Ioc 0 (H ⟨i,e⟩), f g else 0
  have he (i : Fin (r+1)) : T (i.val+1) = ∑ g ∈ Ioc 0 (lowerGrade H i), f g := by
    unfold lowerGrade T
    by_cases hi : i.val < r
    · simp [hi,Nat.succ_lt_succ hi]
    · simp [hi,show ¬i.val+1 < r+1 by omega]
  have hd (i : Fin (r+1)) :
      (∑ g ∈ Ioc (lowerGrade H i) (H i), f g) = T i.val - T (i.val+1) := by
    rw [he,eq_sub_iff_add_eq,add_comm,split_integer_cells _ (Nat.zero_le _) (h i)]
    simp only [T,dite_eq_left i.isLt,Fin.eta]
  simp_rw [hd]
  rw [Fin.sum_univ_eq_sum_range (fun i => T i - T (i+1)) _,sum_range_sub']
  simp [T]

private theorem grade_count_mono {d : ℕ} {a high : Fin d → ℕ} (ha : ∀ j, a j ≤ high j)
    (g : ℕ) : gradeCount a g ≤ gradeCount high g :=
  card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (ha j)⟩)

private theorem grade_count_anti {d : ℕ} (a : Fin d → ℕ) :
    Antitone (gradeCount a) :=
  fun _ _ hg => card_le_card (fun _ hj => mem_filter.mpr ⟨mem_univ _,hg.trans (mem_filter.mp hj).2⟩)

/-- Exact layer counting before excluding gaps and pivot cells. -/
private theorem price_layers {d r : ℕ} (high a : Fin d → ℕ) (n H : Fin (r+1) → ℕ)
    (hn : ∀ i, n i ≤ d) (h : ∀ i, lowerGrade H i ≤ H i)
    (active : ∀ i g, lowerGrade H i < g → g ≤ H i →
      ∀ j : Fin d, j.val < n i ↔ g ≤ high j)
    (htop : ∀ j, high j ≤ H 0) (ha : ∀ j, a j ≤ high j) :
    (∑ j, ((high j - a j : ℕ) : ℝ)) =
      ∑ i, ∑ g ∈ Ioc (lowerGrade H i) (H i), ((n i - gradeCount a g : ℕ) : ℝ) := by
  simp_rw [Nat.cast_sub (ha _)]
  rw [sum_sub_distrib,← grade_layers high _ htop,← grade_layers a (H 0)
    (fun j => (ha j).trans (htop j)),← sum_sub_distrib,
    ← stage_telescope H (fun g => (gradeCount high g : ℝ) - gradeCount a g) h]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro g hg
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hg
  have hcount : gradeCount high g = n i := by
    have e : (univ.filter fun j => g ≤ high j) =
        (univ.filter fun j : Fin d => j.val < n i) := by
      ext j
      simp [active i g hl hu j]
    rw [gradeCount,e,Fin.card_filter_val_lt,min_eq_right (hn i)]
  rw [← hcount,Nat.cast_sub (grade_count_mono ha g)]


private theorem sum_upper (s : Finset ℕ) (f : ℕ → ℝ)
    {t : ℝ} (h : ∀ i ∈ s, f i ≤ t) :
    ∑ i ∈ s, f i ≤ (s.card:ℝ)*t := by
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s f t h

/-- A monotone loss bounded by d. Dropping a lower interval costs no
more than its length times the retained average. Dropping up to d other
grades costs at most d². -/
private theorem trim_band {d v l h : ℕ} (hv : v ≤ l) (hl : l+d < h)
    (a : Fin d → ℕ) (f : ℕ → ℝ) (hm : Monotone f) (hp : ∀ g, 0 ≤ f g)
    (hu : ∀ g, f g ≤ d) :
    let U := (Ioc l h).filter (fun g => g ∉ Set.range a)
    let avg := (∑ g ∈ U, f g) / U.card
    0 ≤ avg ∧ avg ≤ d ∧
      ∑ g ∈ Ioc v h, f g ≤ ((h:ℝ)-v) * avg + (d:ℝ)^2 := by
  let U := (Ioc l h).filter (fun g => g ∉ Set.range a)
  let V := (Ioc l h).filter (fun g => g ∈ Set.range a)
  let avg := (∑ g ∈ U, f g) / U.card
  have hs : V.card ≤ d := by
    have sub : V ⊆ univ.image a := by
      intro g hg
      obtain ⟨i,rfl⟩ := (mem_filter.mp hg).2
      exact mem_image_of_mem _ (mem_univ i)
    exact (card_le_card sub).trans (card_image_le.trans (card_fin d).le)
  have hc : V.card + U.card = h-l := by
    simpa only [V,U,Nat.card_Ioc] using
      (card_filter_add_card_filter_not (s:=Ioc l h) (fun g => g ∈ Set.range a))
  have hpos : (0:ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have avg0 : 0 ≤ avg := div_nonneg (sum_nonneg fun _ _ => hp _) hpos.le
  have avgD : avg ≤ d := by
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact sum_upper _ _ (fun _ _ => hu _)
  have gap : (∑ g ∈ Ioc v l, f g) ≤ ((l:ℝ)-v)*avg := by
    rw [← Nat.cast_sub hv,← Nat.card_Ioc]
    apply sum_upper
    intro g hg
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => hm
      ((mem_Ioc.mp hg).2.trans (mem_Ioc.mp (mem_filter.mp hi).1).1.le)
  have jump : (∑ g ∈ V, f g) ≤ (d:ℝ)^2 := by
    rw [sq]
    exact (sum_upper V f (fun _ _ => hu _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg _))
  have kept : (∑ g ∈ U, f g) ≤ ((h:ℝ)-l)*avg := by
    have hU : (U.card:ℝ) ≤ (h:ℝ) - l := by
      rw [← Nat.cast_sub (show l ≤ h by omega)]
      exact Nat.cast_le.mpr (by omega)
    have e : (U.card:ℝ) * avg = ∑ g ∈ U, f g := mul_div_cancel₀ _ hpos.ne'
    exact e.symm.le.trans (mul_le_mul_of_nonneg_right hU avg0)
  refine ⟨avg0,avgD,?_⟩
  have part : (∑ g ∈ V, f g) + (∑ g ∈ U, f g) = ∑ g ∈ Ioc l h, f g :=
    sum_filter_add_sum_filter_not _ (fun g => g ∈ Set.range a) _
  rw [← split_integer_cells f hv (by omega : l ≤ h),← part]
  change _ ≤ ((h:ℝ)-v)*avg + (d:ℝ)^2
  linarith only [jump,kept,gap]

private theorem stage_price {v l h n d : ℕ} {Q cost : ℝ} (hv : v ≤ l)
    (hl : l+d < h) (hc : (h:ℝ)-v ≤ Q*cost + 1) (hn : n ≤ d) (a : Fin d → ℕ) :
    let U := (Ioc l h).filter (fun g => g ∉ Set.range a)
    (∑ g ∈ Ioc v h, ((n - gradeCount a g : ℕ):ℝ)) ≤
      Q * ((∑ g ∈ U, cost * ((n - gradeCount a g : ℕ):ℝ)) / U.card)
        + ((d:ℝ)^2 + d) := by
  let f := fun g => ((n - gradeCount a g : ℕ):ℝ)
  have hm : Monotone f := by
    intro g j hgj
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (grade_count_anti a hgj) _)
  have hu (g) : f g ≤ d := Nat.cast_le.mpr ((Nat.sub_le n _).trans hn)
  obtain ⟨h0,hd,ha⟩ := trim_band hv hl a f hm (fun _ => Nat.cast_nonneg _) hu
  let U := (Ioc l h).filter (fun g => g ∉ Set.range a)
  let avg := (∑ g ∈ U, f g) / U.card
  refine le_trans ha ?_
  rw [← mul_sum,mul_div_assoc]
  change ((h:ℝ)-v)*avg+(d:ℝ)^2 ≤ Q*(cost*avg)+((d:ℝ)^2+d)
  have e : ((h:ℝ)-v)*avg ≤ (Q*cost+1)*avg := mul_le_mul_of_nonneg_right hc h0
  change avg ≤ d at hd
  linarith only [e,hd]


/-- The deterministic price inequality of CellBands. The one-unit
rounding error in each high-to-high length costs at most k-1. -/
theorem band_price {k r : ℕ} (F : EntropyFlag k r) {b Q C : ℝ}
    (_hq : 0 < Q) (hc : 0 ≤ C) (N high : Fin (k-1) → ℕ) (n H l : Fin (r+1) → ℕ)
    (hn : ∀ i, n i ≤ k-1)
    (hN : Real.log (gridVolume N) ≤ ∑ j, ((high j : ℝ) + C))
    (hsep : ∀ i, (if h : i.val < r then H ⟨i.val+1, by omega⟩ else 0) ≤ l i)
    (hcost : ∀ i, (H i : ℝ) -
      (if h : i.val < r then (H ⟨i.val+1, by omega⟩ : ℝ) else 0) ≤ Q * stageCost F b i + 1)
    (hsize : ∀ i, l i + (k-1) < H i)
    (hactive : ∀ i g, (if h : i.val < r then H ⟨i.val+1,by omega⟩ else 0) < g →
      g ≤ H i → ∀ j : Fin (k-1), j.val < n i ↔ g ≤ high j)
    (htop : ∀ j, high j ≤ H 0) (a : Fin (k-1) → ℕ) (ha : ∀ j, a j ≤ high j) :
    max (Real.log (gridVolume N) - ∑ j, (a j:ℝ)) (∑ j, ((high j - a j : ℕ):ℝ)) ≤
      Q * (∑ i, let U := (Ioc (l i) (H i)).filter (fun g => g ∉ Set.range a);
        (∑ g ∈ U, stageCost F b i * ((n i - gradeCount a g : ℕ):ℝ)) / U.card) +
      (((k-1:ℕ):ℝ)*C + (r+1:ℝ)*(k:ℝ)*(k+3)) := by
  let d := k-1
  let fee := (d:ℝ)^2+d
  let rent (i : Fin (r+1)) :=
    let U := (Ioc (l i) (H i)).filter (fun g => g ∉ Set.range a)
    (∑ g ∈ U, stageCost F b i * ((n i - gradeCount a g : ℕ):ℝ)) / U.card
  have he : ∀ i, lowerGrade H i ≤ l i := hsep
  have hh (i) : lowerGrade H i ≤ H i := (he i).trans (by have := hsize i; omega)
  have stage (i : Fin (r+1)) :
      (∑ g ∈ Ioc (lowerGrade H i) (H i), ((n i - gradeCount a g : ℕ):ℝ)) ≤
        Q * rent i + fee := by
    have cost : (H i:ℝ) - lowerGrade H i ≤ Q * stageCost F b i + 1 := by
      by_cases hi : i.val < r <;> simpa [lowerGrade,hi] using hcost i
    exact stage_price (he i) (hsize i) cost (hn i) a
  have loss : (∑ j, ((high j - a j : ℕ):ℝ)) ≤
      Q * (∑ i, rent i) + ((r:ℝ)+1) * ((k:ℝ)*(k+3)) := by
    rw [price_layers high a n H hn hh hactive htop ha]
    refine le_trans (sum_le_sum fun i _ => stage i) ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_fin,Nat.cast_add,Nat.cast_one]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd : (d:ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
    unfold fee
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d : (0:ℝ) ≤ d) hd 2
    nlinarith
  have e : (∑ j, ((high j - a j : ℕ):ℝ)) =
      (∑ j, (high j:ℝ)) - ∑ j, (a j:ℝ) := by
    simp_rw [Nat.cast_sub (ha _),sum_sub_distrib]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_fin] at hN
  change max _ _ ≤ Q*(∑ i, rent i) + _
  apply max_le
  · linarith only [e,hN,loss]
  · linarith only [loss,mul_nonneg (Nat.cast_nonneg (k-1) : (0:ℝ) ≤ (↑(k-1 : ℕ) : ℝ)) hc]

end
end Rigidity
